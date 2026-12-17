import ExactCVP.ReleaseProjectRowsResult

/-! # Boundary executions with a signed, nonintegral basis -/

namespace CVPRelease.ProjectRows.Boundary

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib.Compose (Runs)
open FlagLayout (Bases Layout Header)
open CVP.Parameters (Schedule)

/-- The three regions abut. The only input array occupies 329 through 340. -/
def buf : Bases := ⟨329, 341, 350⟩

def cols : GramCore.Data 3 3 := ![![1,-2,1], ![-2,1,0], ![0,1,-1]]
def rhs : GramCore.Column 3 := ![0,3,-1]
def basis : Spec.Basis 3 3 := !![1/2,-1,0; -1,1/2,1/2; 1/2,0,-1/2]
def target : Fin 3 → ℚ := ![0,3/2,-1/2]

theorem layout : Layout 1 3 3 buf := by constructor <;> decide

theorem full : LinearIndependent ℚ basis.col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  norm_num [basis, Matrix.det_fin_three]

theorem represents : GramRebase.Represents cols rhs 2 basis target := by
  refine ⟨by decide, fun j => ?_, ?_⟩
  · funext i
    rw [GramCore.basis_col, ← GramInteger.cast_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases j <;> fin_cases i <;> norm_num [basis, cols, Matrix.col_apply]
  · funext i
    rw [← GramInteger.cast_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> norm_num [target, rhs]

theorem small : GramRAM.Small 2 cols rhs := by
  constructor
  · intro j i
    fin_cases j <;> fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

noncomputable def packed (x : Memory) : Memory :=
  let a := ((x.update 329 1).update 330 (-2)).update 331 1
  let b := ((a.update 332 (-2)).update 333 1).update 334 0
  let d := ((b.update 335 0).update 336 1).update 337 (-1)
  ((d.update 338 0).update 339 3).update 340 (-1)

/-- All other registers and the change-of-basis array retain arbitrary data. -/
noncomputable def entry (c : Schedule) (k : ℕ) (x : Memory) : Memory :=
  let a := (((packed x).update 240 3).update 241 3).update 242 1
  let b := ((a.update 243 2).update 244 329).update 245 341
  let d := ((b.update 246 350).update 247 k).update 248 (↑(3-k : ℕ))
  let e := (d.update 249 (Regime.main c 3).toNat).update 250 (SafeStart.a 1)
  let f := ((e.update 251 c.q).update 252 c.h).update 253 (SafeStart.initialWidth c 3)
  (f.update 254 1).update 255 0

variable (c : Schedule) (k : ℕ) (x : Memory)

theorem header : Header c 1 3 3 2 buf k (entry c k x) := by
  constructor <;> simp [entry, buf, Finsupp.update_apply]

theorem high (i : ℕ) (hi : 256 ≤ i) : entry c k x i = packed x i := by
  simp [entry, Finsupp.update_apply, show i ≠ 240 by omega, show i ≠ 241 by omega,
    show i ≠ 242 by omega, show i ≠ 243 by omega, show i ≠ 244 by omega,
    show i ≠ 245 by omega, show i ≠ 246 by omega, show i ≠ 247 by omega,
    show i ≠ 248 by omega, show i ≠ 249 by omega, show i ≠ 250 by omega,
    show i ≠ 251 by omega, show i ≠ 252 by omega, show i ≠ 253 by omega,
    show i ≠ 254 by omega, show i ≠ 255 by omega]

theorem data : GramRAM.Packed (entry c k x) buf.cols cols rhs := by
  apply GramRAM.packed_iff.mpr
  constructor
  · intro j i
    rw [high c k x _ (by dsimp [buf]; omega)]
    fin_cases j <;> fin_cases i <;> simp [packed, buf, cols, Finsupp.update_apply]
  · intro i
    rw [high c k x _ (by dsimp [buf]; omega)]
    fin_cases i <;> simp [packed, buf, rhs, Finsupp.update_apply]

theorem tail (i : ℕ) (hi : 341 ≤ i) : entry c k x i = x i := by
  rw [high _ _ _ _ (by omega)]
  simp [packed, Finsupp.update_apply, show i ≠ 329 by omega, show i ≠ 330 by omega,
    show i ≠ 331 by omega, show i ≠ 332 by omega, show i ≠ 333 by omega,
    show i ≠ 334 by omega, show i ≠ 335 by omega, show i ≠ 336 by omega,
    show i ≠ 337 by omega, show i ≠ 338 by omega, show i ≠ 339 by omega, show i ≠ 340 by omega]

theorem unused (fresh : Guest.Clean 350 x) : Guest.Clean buf.free (entry c k x) := by
  intro i hi
  change 350 ≤ i at hi
  exact (tail c k x i (by omega)).trans (fresh i hi)

/-- No pivot, maximum trailer length and arbitrary old destination words.
The first row distinguishes column-major and row-major interpretations. -/
theorem zero_cut :
    Runs (window buf 3 3 0 2) projectText (entry c 0 x) 265 (writes buf 3 3 0) (fun u =>
      u 230 = 3 ∧ u 231 = 3 ∧ u 232 = 362 ∧ u 235 = 2 ∧ u 239 = 374 ∧
      u 362 = 1 ∧ u 363 = -2 ∧ u 364 = 0 ∧ u 365 = -2 ∧ u 366 = 1 ∧
      u 367 = 1 ∧ u 368 = 1 ∧ u 369 = 0 ∧ u 370 = -1 ∧ u 374 = x 374) := by
  have res := (runs (header c 0 x) layout (data c 0 x) (by decide) le_rfl
    (represents.independent full) small (by decide)).1
  rw [show ticks 3 3 0 = 265 by decide] at res
  apply res.result
  intro u fr h
  have keep := preserved layout (by decide : 0 < 3) fr
  refine ⟨h.rows, h.cols, h.base, h.denom.trans ?_, h.next,
    (h.table 0 0).trans ?_, (h.table 0 1).trans ?_, (h.table 0 2).trans ?_,
    (h.table 1 0).trans ?_, (h.table 1 1).trans ?_, (h.table 1 2).trans ?_,
    (h.table 2 0).trans ?_, (h.table 2 1).trans ?_, (h.table 2 2).trans ?_,
    (keep.beyond 374 le_rfl).trans (tail c 0 x _ (by decide))⟩ <;> decide

/-- After one visit a two-column signed rectangle overlaps one word of the
old target. The two copied target words lie beyond the rectangle. -/
theorem rectangular (fresh : Guest.Clean 350 x) :
    Runs (window buf 3 3 1 2) projectText (entry c 1 x) 534 (writes buf 3 3 1) (fun u =>
      u 230 = 3 ∧ u 231 = 2 ∧ u 232 = 361 ∧ u 235 = 12 ∧ u 239 = 369 ∧
      u 361 = -8 ∧ u 362 = 3 ∧ u 363 = -2 ∧ u 364 = 0 ∧ u 365 = 4 ∧ u 366 = -3 ∧
      u 349 = x 349 ∧ Guest.Clean 369 u) := by
  have res := (certified (header c 1 x) layout (data c 1 x) (unused c 1 x fresh) (by decide)
    le_rfl represents full small (by decide)).1
  rw [show ticks 3 3 1 = 534 by decide] at res
  apply res.result
  intro u fr h
  have keep := preserved layout (by decide : 1 < 3) fr
  refine ⟨h.rows, h.cols, h.base, h.denom.trans ?_, h.next,
    (h.table 0 0).trans ?_, (h.table 0 1).trans ?_, (h.table 1 0).trans ?_,
    (h.table 1 1).trans ?_, (h.table 2 0).trans ?_, (h.table 2 1).trans ?_,
    (keep.high 349 (by decide) (by decide)).trans (tail c 1 x _ (by decide)), h.clean⟩ <;> decide

/-- Two visits leave one column. The denominator is 14 times the input
scale, and the final numerator step divides by the previous pivot 6.
Both caller fragments and both incoming counters are arbitrary. -/
theorem last_column (fresh : Guest.Clean 350 x) (pre rest : Program) (time peak : ℕ) :
    let s : State := ⟨pre.length, entry c 2 x, false, time, peak⟩
    let P := pre ++ (program pre.length ++ rest)
    ∃ z, run P 717 s = PMF.pure z ∧ z.pc = pre.length+132 ∧ z.halted = false ∧
      z.mem 230 = 3 ∧ z.mem 231 = 1 ∧ z.mem 232 = 360 ∧ z.mem 235 = 28 ∧
      z.mem 239 = 364 ∧ z.mem 360 = -1 ∧ z.mem 361 = -2 ∧ z.mem 362 = -3 ∧
      z.mem 246 = 350 ∧ z.mem 247 = 2 ∧ z.mem 349 = x 349 ∧ Guest.Clean 364 z.mem ∧
      z.time ≤ time + fee buf 3 3 2 2 pre.length ∧
      ∀ fuel, run P (717+fuel) s = run P fuel z := by
  intro s P
  have here : At P s.pc (program s.pc) := by
    simpa only [Nat.zero_add] using (At.self P).right.left
  obtain ⟨z, h, _, _, law, pc, live, _, keep, out, bill, _⟩ :=
    placed (s := s) (header c 2 x) layout (data c 2 x) (unused c 2 x fresh)
      (by decide) le_rfl represents full small (by decide) rfl here
  have clock : ticks 3 3 2 = 717 := by decide
  rw [clock] at law
  refine ⟨z, law, pc, live, out.rows, out.cols, out.base, out.denom.trans ?_, out.next,
    (out.table 0 0).trans ?_, (out.table 1 0).trans ?_, (out.table 2 0).trans ?_,
    out.header.next, out.header.index,
    (keep.high 349 (by decide) (by decide)).trans (tail c 2 x _ (by decide)),
    out.clean, bill, fun fuel => ?_⟩
  all_goals first | decide | rw [← clock]; exact h.resume fuel

#print axioms zero_cut
#print axioms rectangular
#print axioms last_column
end CVPRelease.ProjectRows.Boundary
