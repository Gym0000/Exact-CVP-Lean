import ExactCVP.ReleaseRawCacheRead

/-! # Empty buffers and a relocated signed rectangular execution -/

namespace CVPRelease.RawCache

open LinftySVP.Algorithm (bits Memory State Program Instr run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column basis)
open RationalChart CVPBase

/-- There is still a target column and a one-word denominator allocation at rank zero. -/
theorem zero_rank {x u f m w : ℕ} {D : ℤ} {s : Memory} {X : Data m 0} {y : Column m}
    (h : Input x u f D X y s) (small : Edge.Fits w y) (pos : 0 < D) (den : bits D ≤ w) :
    Runs (window f m 0 w) text s (8*m+53) (writes f m 0) (fun v =>
      Edge.RowAt v f y ∧ v (f+m) = D ∧ v 38 = 1 ∧ v 230 = 0 ∧
      v 231 = ((f+m : ℕ) : ℤ) ∧ v 232 = ((f+m+1 : ℕ) : ℤ) ∧ Guest.Clean (f+m+1) v) := by
  have rate : ticks m 0 = 8*m+53 := by
    have eq := tick_rate m 0
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at eq
    omega
  rw [← rate]
  apply (runs h linearIndependent_empty_type ⟨fun i => Fin.elim0 i, small⟩ pos den).result
  intro v _ out
  have ptr : base f m 0 = f+m := by simp [base]
  rw [← ptr]
  refine ⟨?_, out.materialized.den, out.scale, out.rank, out.cache, out.dest, out.clean⟩
  simpa [GramCore.run] using out.gram.target

/-- At the lowest legal address, x, u, f and a may all coincide. -/
theorem empty {s : Memory} (args : Registers 258 258 258 0 0 1 s) (clean : Guest.Clean 258 s) :
    Runs (window 258 0 0 1) text s 53 (writes 258 0 0) (fun v =>
      v 244 = 258 ∧ v 245 = 258 ∧ v 246 = 258 ∧ v 230 = 0 ∧ v 231 = 258 ∧
      v 232 = 259 ∧ v 258 = 1 ∧ v 257 = s 257 ∧ Guest.Clean 259 v) := by
  let X : Data 0 0 := fun i => Fin.elim0 i
  let y : Column 0 := fun i => Fin.elim0 i
  have h : Input 258 258 258 1 X y s :=
    ⟨args, ⟨le_rfl, le_rfl, le_rfl⟩, fun _ _ i => Fin.elim0 i, clean⟩
  apply (runs (w := 1) h linearIndependent_empty_type
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ (by decide) (by decide)).result
  intro v _ out
  exact ⟨out.cols, out.change, out.free, out.rank, out.cache, out.dest, out.materialized.den,
    out.high 257 le_rfl (by decide), out.clean⟩

def sample : Data 3 2 := ![![1,-1,0], ![1,2,0]]
def target : Column 3 := ![2,-3,4]

theorem sample_rank : LinearIndependent ℚ (basis sample).col := by
  rw [linearIndependent_iff_gsLengthSq_pos]
  intro j
  rw [← Exact.lengthSq_eq]
  fin_cases j <;> decide

theorem sample_small : GramRAM.Small 4 sample target := by
  constructor
  · intro j i
    fin_cases j <;> fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

/-- Only the six input registers and nine data words are supplied.
The four transform entries, old header, control and scratch words are arbitrary. -/
noncomputable def fixture (s : Memory) : Memory :=
  let a := ((s.update 215 258).update 216 267).update 217 271
  let b := ((a.update 240 2).update 241 3).update 243 11
  let c := ((b.update 258 1).update 259 (-1)).update 260 0
  let d := ((c.update 261 1).update 262 2).update 263 0
  ((d.update 264 2).update 265 (-3)).update 266 4

theorem fixture_keep {s : Memory} (i : ℕ) (hi : 267 ≤ i) : fixture s i = s i := by
  have ne (j : ℕ) (lt : j < 267) : i ≠ j := by omega
  simp (disch := decide) [fixture, Finsupp.update_apply, ne]

theorem fixture_input {s : Memory} (h : Guest.Clean 271 s) :
    Input 258 267 271 11 sample target (fixture s) := by
  refine ⟨?_, ⟨le_rfl, le_rfl, le_rfl⟩, GramRAM.packed_iff.mpr ⟨?_, ?_⟩,
    fun i hi => (fixture_keep i (by omega)).trans (h i hi)⟩
  · constructor <;> simp [fixture, Finsupp.update_apply]
  · intro j i
    fin_cases j <;> fin_cases i <;> simp [fixture, sample, Finsupp.update_apply]
  · intro i
    fin_cases i <;> simp [fixture, target, Finsupp.update_apply]

/-- The code is above the data. The residual target ends in 36, whereas the
cache uses the original target and contains 5 and -3. The zero at 282 must
be stored even though the incoming word is already zero. -/
theorem relocated (s : Memory) (clean : Guest.Clean 271 s) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 512 (.halt : Instr) ++ (program 512 ++ rest)
    let z : State := ⟨512, fixture s, false, time, peak⟩
    ∃ v, run P 773 z = PMF.pure v ∧ v.pc = 695 ∧ v.halted = false ∧
      v.mem 244 = 258 ∧ v.mem 245 = 267 ∧ v.mem 246 = 271 ∧
      v.mem 230 = 2 ∧ v.mem 231 = 280 ∧ v.mem 232 = 291 ∧
      (∀ j, 267 ≤ j → j < 271 → v.mem j = s j) ∧ v.mem 279 = 36 ∧
      WordsAt v.mem 280 [2,-1,0,9,5,-3,2,9,1,2,11] ∧
      CacheRAM.Stores P z 773 280 2 v.mem ∧ Guest.Clean 291 v.mem ∧
      v.time ≤ time + 18356431 ∧ ∀ k, run P (773+k) z = run P k v := by
  intro P z
  have here : At P 512 (program 512) := by
    simpa only [List.length_replicate, Nat.zero_add] using (At.self P).right.left
  obtain ⟨v, done⟩ := placed (s := z) (fixture_input clean) sample_rank sample_small
    (by decide) (by decide) rfl here
  have out := done.result
  have flat := out.materialized.flat
  rw [show CacheRAM.words (GramRebase.cache 11 sample target) =
    [2,-1,0,9,5,-3,2,9,1,2,11] by decide] at flat
  have cost : (window 271 3 2 4).unit 695 * ticks 3 2 = 18356431 := by decide
  refine ⟨v, done.deterministic, done.next, done.live, out.cols, out.change, out.free,
    out.rank, out.cache, out.dest, fun j lo hi =>
      (out.high j (by omega) hi).trans (fixture_keep j lo),
    (out.gram.target 2).trans (by decide), flat, done.stores, out.clean,
    done.cost.trans_eq (congrArg (time + ·) cost), ?_⟩
  intro k
  change run P (ticks 3 2 + k) z = _
  rw [LinftySVP.Algorithm.run_add, done.deterministic, PMF.pure_bind]

#print axioms zero_rank
#print axioms empty
#print axioms sample_rank
#print axioms sample_small
#print axioms fixture_keep
#print axioms fixture_input
#print axioms relocated

end CVPRelease.RawCache
