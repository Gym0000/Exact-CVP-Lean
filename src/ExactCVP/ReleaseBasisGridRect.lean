import ExactCVP.ReleaseBasisGridPlaced

/-! # A rectangular signed test with a redundant scale and a relocated PC -/

namespace CVPRelease.BasisGrid.Boundary

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open CVP.Parameters (Schedule)

/-- Test fixture for the completed header. No temporary register, destination
pointer, identity or canonical field is initialized by this definition. -/
noncomputable def flag (c : Schedule) (a : Bases) (m n : ℕ) (D : ℤ) (s : Memory) : Memory :=
  let r := (((s.update 240 n).update 241 m).update 242 1).update 243 D
  let b := (((r.update 244 a.cols).update 245 a.change).update 246 a.free).update 247 n
  let u := ((b.update 248 0).update 249 (Regime.main c n).toNat).update 250 (SafeStart.a 1)
  let v := ((u.update 251 c.q).update 252 c.h).update 253 (SafeStart.initialWidth c n)
  (v.update 254 1).update 255 0

theorem flag_header (c : Schedule) (a : Bases) (m n : ℕ) (D : ℤ) (s : Memory) :
    Header c 1 m n D a n (flag c a m n D s) := by
  constructor <;> simp [flag, Finsupp.update_apply]

theorem flag_high (c : Schedule) (a : Bases) (m n : ℕ) (D : ℤ) (s : Memory)
    (i : ℕ) (hi : 256 ≤ i) : flag c a m n D s i = s i := by
  simp (disch := omega) only [flag, Finsupp.update_apply, ite_eq_right]

namespace Rectangular
open GridRAM.Boundary (sample sample_values)

def buf : Bases := ⟨320,324,325⟩
def cols : GramCore.Data 2 1 := ![![-9,0]]
def rhs : GramCore.Column 2 := ![4,-2]
def target : Fin 2 → ℚ := ![1/3,-1/6]

/-- The denominator of the matrix entry is four. The full product is
seventy-two. A scale of twelve represents both matrix and target. -/
theorem scales :
    Twice.inputDen sample 0 = 4 ∧ Twice.inputDen sample target = 72 ∧
    GramRebase.Represents cols rhs 12 sample target := by
  refine ⟨by decide +kernel, by decide +kernel, by decide, ?_, ?_⟩
  · intro j
    funext i
    rw [GramCore.basis_col, GramCore.cast_eq, Pi.smul_apply, smul_eq_mul]
    fin_cases j; fin_cases i <;> decide +kernel
  · funext i
    rw [GramCore.cast_eq, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> decide +kernel

theorem full : LinearIndependent ℚ sample.col := by
  rw [linearIndependent_unique_iff]
  intro h
  exact (show sample.col default 0 ≠ 0 by decide +kernel) (congrFun h 0)

/-- Any stale scratch contents and the arbitrary single change word survive
in the initial fixture. The suffix beginning at 325 is clean. -/
noncomputable def entry (c : Schedule) (s : Memory) : Memory :=
  let b := s.filter (· < 325)
  flag c buf 2 1 12 ((((b.update 320 (-9)).update 321 0).update 322 4).update 323 (-2))

theorem tail (c : Schedule) (s : Memory) (i : ℕ) (hi : 324 ≤ i) :
    entry c s i = if i < 325 then s i else 0 := by
  rw [entry, flag_high _ _ _ _ _ _ _ (by omega)]
  simp only [Finsupp.update_apply, Finsupp.filter_apply]
  split_ifs <;> first | rfl | omega

theorem start (c : Schedule) (s : Memory) :
    Start c 1 buf cols rhs 12 sample target 4 (entry c s) := by
  refine ⟨flag_header .., by constructor <;> decide, ?_, ?_, scales.2.2, full, by decide,
    ?_, by decide⟩
  · apply GramRAM.packed_iff.mpr
    constructor
    · intro j i
      rw [entry, flag_high _ _ _ _ _ _ _ (by dsimp [buf]; omega)]
      fin_cases j; fin_cases i <;> simp [buf, cols, Finsupp.update_apply]
    · intro i
      rw [entry, flag_high _ _ _ _ _ _ _ (by dsimp [buf]; omega)]
      fin_cases i <;> simp [buf, rhs, Finsupp.update_apply]
  · intro i hi
    change 325 ≤ i at hi
    rw [tail _ _ _ (by omega), ite_eq_right (by omega)]
  · constructor
    · intro j i
      fin_cases j; fin_cases i <;> decide
    · intro i
      fin_cases i <;> decide

/-- A high PC, arbitrary caller clocks, old scratch and continuation. The
first and last table pairs are checked at their physical addresses. -/
theorem relocated (c : Schedule) (s : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 4096 (.halt : LinftySVP.Algorithm.Instr) ++ (program 4096 ++ rest)
    let x : State := ⟨4096, entry c s, false, time, peak⟩
    ∃ z k, k ≤ 1280 ∧ run P k x = PMF.pure z ∧ z.pc = 4443 ∧ z.halted = false ∧
      DenomRAM.Billed P x z k ∧ z.time ≤ time + fee buf 2 1 4 4096 k ∧
      z.mem 247 = 1 ∧ z.mem 248 = 0 ∧ z.mem 324 = s 324 ∧
      z.mem 322 = 4 ∧ z.mem 323 = -2 ∧
      z.mem 232 = 328 ∧ z.mem 328 = -9 ∧ z.mem 329 = 0 ∧ z.mem 338 = 1 ∧
      z.mem 234 = 343 ∧ WordsAt z.mem 343 [2,1,-3,4,0,1] ∧
      z.mem 236 = 349 ∧ z.mem 237 = 41 ∧ z.mem 238 = 3 ∧ z.mem 239 = 431 ∧
      GridRAM.PairAt z.mem 349 (1,16777216) ∧ GridRAM.PairAt z.mem 429 (9^40,2^104) ∧
      readGrid z.mem = GridSolve.widths sample ∧ Guest.Clean 431 z.mem ∧
      ∀ fuel, run P (k+fuel) x = run P fuel z := by
  intro P x
  have site : At P x.pc (program x.pc) := GridRAM.Boundary.padded 4096 _ rest
  obtain ⟨z, k, ex⟩ := placed (x := x) (start c s) rfl site
  have h := ex.result
  have sz := sample_values.2.1
  have dur := ex.measured
  have count := h.profile.count
  have width := h.profile.measured
  have free := h.profile.next
  have clean := h.clean
  have first := h.grid.endpoints.1
  have last : GridRAM.PairAt z.mem 429 (GridRAM.term 2 1 (Grid.entryBits sample) 40) :=
    h.grid.pair (i := 40) (by rw [sz]; decide)
  rw [sz] at dur count width free clean first last
  rw [show GridRAM.term 2 1 3 40 = (9^40,2^104) by decide +kernel] at last
  have words := h.canonical.fields
  rw [show Spec.basisFields sample = [2,1,-3,4,0,1] by decide +kernel] at words
  have saved : z.mem 324 = s 324 := (h.preserved.high 324 (by decide) (by decide)).trans
    (tail c s 324 le_rfl)
  exact ⟨z, k, dur, ex.law, ex.pc, ex.live, ex.bill, ex.time, h.header.index, h.header.left, saved,
    h.packed.target 0, h.packed.target 1, h.input.args.left, h.input.left 0 0,
    h.input.left 1 0, h.input.right 0 0, h.input.args.dest, words, h.profile.base,
    count, width, free, first, last, h.decode, clean, ex.resume⟩

#print axioms flag_header
#print axioms flag_high
#print axioms tail
#print axioms scales
#print axioms full
#print axioms start
#print axioms relocated

end Rectangular
end CVPRelease.BasisGrid.Boundary
