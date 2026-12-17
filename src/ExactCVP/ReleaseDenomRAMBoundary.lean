import ExactCVP.ReleaseDenomRAMTables
import ExactCVP.ReleaseDenomRAMLinked

/-! # Boundary cases on real returning runs -/

namespace CVPRelease.DenomRAM.Boundary

open LinftySVP.Algorithm (bits Memory Program State execute run space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis fractions cvpBits)
open CVPBase.Distance (clear)

/-- Empty adjacent reservations can even coincide at the exclusive limit.
The incoming product, both address temporaries and the data are arbitrary. -/
theorem empty_run {m : Memory} (args : Args 258 258 0 m) :
    Runs (window 258 0) denomText m 10 {20,21,220,256} (fun u =>
      u 220 = 1 ∧ u 21 = 0 ∧ u 22 = m 22 ∧ u 23 = m 23 ∧
      (∀ a : ℕ, 257 ≤ a → u a = m a) ∧ Args 258 258 0 u) := by
  let q : Fin 0 → Pair := Fin.elim0
  have lay : Layout (window 258 0) 258 258 0 :=
    ⟨by decide, by decide, le_rfl, le_rfl, apart_disjoint (.inl le_rfl)⟩
  have data : Ready 258 258 q m := ⟨args, fun i => i.elim0, fun i => i.elim0⟩
  have fit : Fits 0 q := fun i => i.elim0
  have path := kernel_run lay data fit le_rfl
  apply path.result
  intro u fr h
  change SameOutside {20,21,220,256} m u at fr
  exact ⟨by rw [h.result, product_eq]; simp, by simpa using h.live.count,
    fr 22 (by decide), fr 23 (by decide),
    fun a ha => fr a (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    h.input.toArgs⟩

/-- The rational zero has denominator one. The product 24 differs from
the least common multiple 12. The negative output is stored as an integer. -/
def sample : List ℚ := [-3/4, 0, 1/6]

theorem sample_data :
    fractions sample = [-3,4,0,1,1,6] ∧ listDen sample = 24 ∧
      sample.map (clear (listDen sample)) = [-18,0,4] := by decide +kernel

/-- Populate only the prescribed descriptors and the source. The old
destination, accumulator and all temporary words come from the caller. -/
noncomputable def fixture (m : Memory) : Memory :=
  let a := ((m.update 210 3).update 211 258).update 212 264
  let b := ((a.update 258 (-3)).update 259 4).update 260 0
  ((b.update 261 1).update 262 1).update 263 6

theorem sample_input (m : Memory) :
    Args 258 264 sample.length (fixture m) ∧ WordsAt (fixture m) 258 (fractions sample) ∧
    ∀ z ∈ sample, bits z.num ≤ 3 ∧ z.den.size ≤ 3 := by
  have args : Args 258 264 sample.length (fixture m) := by
    constructor <;> simp [fixture, Finsupp.update_apply, sample]
  have data : WordsAt (fixture m) 258 (fractions sample) := by
    rw [sample_data.1]
    simp [wordsAt_cons, fixture, Finsupp.update_apply]
  refine ⟨args, data, ?_⟩
  simp only [sample, List.mem_cons, List.not_mem_nil, or_false]
  rintro z (rfl | rfl | rfl) <;> decide +kernel

theorem signed_run (m : Memory) :
    Runs (window 267 9) denomText (fixture m) 76 (footprint 264 3)
      (fun u => u 220 = 24 ∧ u 264 = -18 ∧ u 265 = 0 ∧ u 266 = 4 ∧
        WordsAt u 258 [-3,4,0,1,1,6] ∧ u 267 = m 267) := by
  obtain ⟨args, data, fit⟩ := sample_input m
  have lay : Layout (window 267 9) 258 264 sample.length :=
    ⟨by decide, by decide, by decide, le_rfl, apart_disjoint (.inl le_rfl)⟩
  apply (list_run sample lay args data fit le_rfl).result
  rintro u fr ⟨_, common, table, kept, _⟩
  rw [sample_data.2.2] at table
  rw [sample_data.2.1] at common
  rw [sample_data.1] at kept
  simp only [wordsAt_cons, wordsAt_nil, and_true] at table
  refine ⟨common, table.1, table.2.1, table.2.2, kept, ?_⟩
  rw [fr 267 (by rw [footprint, ite_eq_right (by decide), mem_writes]; decide)]
  simp [fixture, Finsupp.update_apply]

/-- Relocated jumps, dirty scratch, arbitrary incoming counters and an
unrestricted continuation. The reserved output ends exactly at 267. -/
theorem relocated (m : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 17 (.halt : LinftySVP.Algorithm.Instr) ++ (code 17 ++ rest)
    let x : State := ⟨17, fixture m, false, time, peak⟩
    ∃ y, run P 76 x = PMF.pure y ∧ y.pc = 47 ∧ y.halted = false ∧
      y.mem 220 = 24 ∧ WordsAt y.mem 264 [-18,0,4] ∧
      y.time ≤ time + 35644 ∧ y.peak ≤ max peak (space (fixture m) + 171) ∧
      ∀ j, run P (76+j) x = run P j y := by
  intro P x
  obtain ⟨args, data, fit⟩ := sample_input m
  have input := list_ready args data
  have ws : Fits 3 (listPairs sample) := fun i => fit _ (List.get_mem sample i)
  have here : At P 17 (code 17) := (At.self P).right.left
  obtain ⟨y, done, law, pc, live, _, cost, _, resume⟩ := kernel_placed (x := x)
    (by decide : 257 < 258) (by decide : 257 < 264) (apart_disjoint (.inl le_rfl))
    input ws rfl here
  have common := done.result.result
  rw [list_product, sample_data.2.1] at common
  have table := done.result.words
  rw [list_table, sample_data.2.2] at table
  have pk := done.sparse_peak
  change y.time ≤ time + charge 267 47 9 3 at cost
  change y.peak ≤ max peak (space (fixture m) + extraSpace 258 264 3 3) at pk
  rw [show charge 267 47 9 3 = 35644 by decide +kernel] at cost
  rw [show extraSpace 258 264 3 3 = 171 by decide +kernel] at pk
  exact ⟨y, law, pc, live, common, table, cost, pk, resume⟩

/-- Reversing the two adjacent reservations is also legal. No rational
normalization is performed on the raw pairs (-6,8) and (0,7). -/
def raw : Fin 2 → Pair := ![⟨-6,8,by decide⟩, ⟨0,7,by decide⟩]

theorem unreduced_run {m : Memory} (input : Ready 260 258 raw m) :
    Runs (window 264 8) denomText m 54 (footprint 258 2) (fun u =>
      u 220 = 56 ∧ u 258 = -42 ∧ u 259 = 0 ∧ Ready 260 258 raw u) := by
  have lay : Layout (window 264 8) 260 258 2 :=
    ⟨by decide, by decide, le_rfl, by decide, apart_disjoint (.inr le_rfl)⟩
  have fit : Fits 4 raw := by intro i; fin_cases i <;> decide
  apply (kernel_run lay input fit le_rfl).result
  intro u _ h
  exact ⟨h.result.trans (by decide), (h.table 0).trans (by decide),
    (h.table 1).trans (by decide), h.input⟩

/-- Both branches at the control-cell boundary. Field 224 is the first
unread word that could be destroyed by an unprotected structured jump. -/
theorem control_boundary :
    Stage.saveTicks 112 = 3 ∧ Stage.saveTicks 113 = 2 ∧
    Stage.callerTicks 112 = 4510 ∧ Stage.callerTicks 113 = 4549 := by decide

def B : Basis 2 1 := Matrix.of ![![-3/4], ![0]]
def t : Fin 2 → ℚ := ![1/6, -2/3]

theorem wire_order :
    Input.fields B t = [2,1,-3,4,0,1,1,6,-2,3] ∧ Twice.inputDen B t = 72 := by decide +kernel

/-- Both matrix entries precede both targets. In particular the middle
zero is a real destination write and the fourth result is negative. -/
theorem public_example (rest : Program) :
    let P := Stage.linked 0 ++ rest
    ∃ k z, execute P (cvpBits B t) k = PMF.pure z ∧ z.pc = 147 ∧ z.halted = false ∧
      z.mem 220 = 72 ∧ z.mem 274 = -54 ∧ z.mem 275 = 0 ∧
      z.mem 276 = 12 ∧ z.mem 277 = -48 ∧
      (Twice.prepare B t t 0).second = 0 ∧ (Twice.prepare B t 0 t).first = 0 := by
  intro P
  obtain ⟨k,z,law,pc,live,h,_⟩ := Stage.raw_append rest B t
  exact ⟨k,z,law,pc,live,h.common.trans (by decide +kernel),
    (h.matrix t 0 0 0).trans (by decide +kernel), (h.matrix 0 t 1 0).trans (by decide +kernel),
    (h.left 0).trans (by decide +kernel), (h.right 1).trans (by decide +kernel), h.left_zero, h.right_zero⟩

/-- No rows, even with a nonzero column count, means that only the two
dimension fields are parsed. The live run returns the empty product. -/
theorem no_rows (n : ℕ) (A : Basis 0 n) (v : Fin 0 → ℚ) :
    ∃ k z, execute (Stage.linked 0) (cvpBits A v) k = PMF.pure z ∧ z.mem 220 = 1 ∧
      z.pc = 147 ∧ z.halted = false := by
  obtain ⟨_, _, z, _, _, _, h, law, pc, live, _⟩ :=
    Stage.raw_run A v (At.self (Stage.linked 0))
  exact ⟨_, z, law, by rw [h.exactDen]; simp [CVPBase.Distance.denominator], pc, live⟩

/-- With no columns, the target starts at slot zero. -/
theorem no_columns (r : ℕ) (v : Fin r → ℚ) :
    ∃ k z, execute (Stage.linked 0) (cvpBits (0 : Basis r 0) v) k = PMF.pure z ∧
      z.mem 220 = ((Twice.inputDen (0 : Basis r 0) v : ℕ) : ℤ) ∧
      ∀ i : Fin r, z.mem (Stage.dest r+i.val) = clear (Twice.inputDen (0 : Basis r 0) v) (v i) := by
  obtain ⟨_, _, z, _, _, _, h, law, _⟩ :=
    Stage.raw_run (0 : Basis r 0) v (At.self (Stage.linked 0))
  refine ⟨_, z, law, h.common, fun i => ?_⟩
  simpa only [Twice.prepare, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using h.left i

/-- The first long case places a negative target numerator in cell 256.
It is still present in the high copy and the signed table after all the
compiler transfers have overwritten the low control cell. -/
theorem control_alias :
    let A : Basis 1 112 := 0
    let v : Fin 1 → ℚ := fun _ => -7
    let xs := cvpBits A v
    ∃ j y z, execute (Stage.linked 0) xs j = PMF.pure y ∧ y.mem 256 = -7 ∧
      execute (Stage.linked 0) xs (j+4549) = PMF.pure z ∧
      z.mem 256 = 1 ∧ z.mem (Stage.source 113+224) = -7 ∧
      z.mem 220 = 1 ∧ z.mem (Stage.dest 113+112) = -7 := by
  intro A v xs
  obtain ⟨j,y,z,parsed,_,out,h,law,_⟩ := Stage.raw_run A v (At.self (Stage.linked 0))
  have low := (Input.resident_of_result parsed.result).target_pair 0
  have high := out.input.num (Fin.natAdd (1*112) (0 : Fin 1))
  rw [pairs, target_index] at high
  have one : Twice.inputDen A v = 1 := by
    rw [Twice.inputDen_eq]
    simp [CVPBase.Distance.denominator, A, v]
  have val := h.left 0
  simp only [Twice.prepare, one] at val
  exact ⟨j,y,z,parsed.law,low.1.trans (by decide +kernel),law,out.control,
    high.trans (by decide +kernel),h.common.trans (by rw [one]; rfl),
    val.trans (by decide +kernel)⟩

/-- A nonsquare matrix distinguishes row-major order from column-major
order. The target follows all six entries and repeats a factor of two. -/
theorem rectangle :
    let A : Basis 2 3 := Matrix.of ![![1/2, -1/3, 0], ![1/5, -2, 3]]
    let v : Fin 2 → ℚ := ![1/2, 4]
    ∃ k z, execute (Stage.linked 0) (cvpBits A v) k = PMF.pure z ∧ z.mem 220 = 60 ∧
      WordsAt z.mem (Stage.dest 8) [30,-20,0,12,-120,180,30,240] := by
  intro A v
  obtain ⟨_, _, z, _, _, out, h, law, _⟩ := Stage.raw_run A v (At.self (Stage.linked 0))
  have table := out.packed_at (Twice.Placement.right v)
  rw [show packed (Twice.prepare A v 0 v) = [30,-20,0,12,-120,180,30,240]
    by decide +kernel] at table
  exact ⟨_, z, law, h.common.trans (by decide +kernel), table⟩

#print axioms empty_run
#print axioms signed_run
#print axioms relocated
#print axioms unreduced_run
#print axioms public_example
#print axioms no_rows
#print axioms no_columns
#print axioms control_alias
#print axioms rectangle

end CVPRelease.DenomRAM.Boundary
