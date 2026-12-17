import ExactCVP.ReleaseCorrBatchFrame

/-! # Failure, empty batches, zero dimension, and repeated calls -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State run bits)
open LinftySVP.Algorithm.Structured (fragment_length testState testState_pc)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib.Compose (address_word mem_rg writePrefix_append)
open Spec (Coeff)
open CVP.FixedMoves (correct)

variable {m n p q k : ℕ} {d : Params m n} {P : Program} {s z : State}
    {xs : List (Coeff n)}

theorem none_survive (bad : ∀ x ∈ xs, d.result x = none) : d.survivors xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [d.survivors_cons, bad x List.mem_cons_self,
      ih (fun y hy => bad y (List.mem_cons_of_mem _ hy))]
    rfl

theorem all_survive (ok : ∀ x ∈ xs, d.result x = some x) : d.survivors xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [d.survivors_cons, ok x List.mem_cons_self,
      ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))]
    rfl

theorem tied_survive (empty : m = 0 ∨ n = 0) (pos : 0 < d.cap) :
    d.survivors xs = xs := by
  apply all_survive
  intro x _
  have stop : CVP.FixedMoves.index d.B d.t d.us x = 0 := by
    apply (CVP.FixedMoves.chosen_spec d.B d.t d.us x).stop.mpr
    intro y _
    rcases empty with rfl | rfl <;> simp [CVPBase.Distance.squared]
  unfold Params.result
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hb, correct, ite_eq_left stop]

namespace Execution

variable (r : Execution d P p q xs s z k)
include r

/-- The precise extent of output writes on every supported path. -/
theorem unused (j : ℕ) (le : j ≤ k) (y : State) (hy : y ∈ (run P j s).support)
    (i : ℕ) (lo : q+(d.survivors xs).length*n ≤ i) (hi : i < q+xs.length*n) :
    y.mem i = s.mem i := by
  have := r.buffers.output
  have := r.buffers.outputEnd
  exact (r.frame_both le hy).2.1 i (by omega) (by omega) (.inr (by omega)) (by omega) (.inr lo)

theorem all_fail (bad : ∀ x ∈ xs, d.result x = none) :
    z.mem 107 = 0 ∧ z.mem 106 = ↑q ∧ z.mem 28 = ↑d.cap ∧
    ∀ j ≤ k, ∀ y ∈ (run P j s).support, ∀ i, q ≤ i → i < q+xs.length*n →
      y.mem i = s.mem i := by
  have none := none_survive bad
  refine ⟨by simpa [none] using r.after.count, by simpa [none] using r.after.dest,
    r.ready.fuel, fun j le y hy i lo hi => r.unused j le y hy i ?_ hi⟩
  simpa [none] using lo

theorem zero_cap (zero : d.cap = 0) :
    z.mem 107 = 0 ∧ z.mem 106 = ↑q ∧ z.mem 28 = 0 ∧
    ∀ j ≤ k, ∀ y ∈ (run P j s).support, ∀ i, q ≤ i → i < q+xs.length*n →
      y.mem i = s.mem i := by
  have bad (x : Coeff n) (_ : x ∈ xs) : d.result x = none := by
    rw [Params.result, zero]
    rfl
  simpa only [zero, Nat.cast_zero] using r.all_fail bad

/-- Every root still passes through the actual caller. Positive capacity
accepts each occurrence while the two cursors stay fixed. -/
theorem zero_dimension (zero : n = 0) (pos : 0 < d.cap) :
    z.mem 107 = ↑xs.length ∧ z.mem 105 = ↑p ∧ z.mem 106 = ↑q ∧ Rows z.mem q xs ∧
      ∀ j ≤ k, ∀ y ∈ (run P j s).support, ∀ i, 258 ≤ i → i < d.base → y.mem i = s.mem i := by
  have all := tied_survive (xs := xs) (.inr zero) pos
  have empty (b : ℕ) : b*n = 0 := by rw [zero, Nat.mul_zero]
  refine ⟨by rw [r.after.count, all], by rw [r.after.source, empty, Nat.add_zero],
    by rw [r.after.dest, empty, Nat.add_zero], all ▸ r.output, ?_⟩
  intro j hj y hy i lo hi
  apply (r.frame_both hj hy).2.1 i (by omega) hi (.inr (by omega)) (by omega)
  rw [empty]
  omega

/-- No moves beyond the implicit zero. Repetitions and signs are retained. -/
theorem no_moves (nil : d.us = []) (pos : 0 < d.cap) :
    z.mem 107 = ↑xs.length ∧ Rows z.mem q xs := by
  have all : d.survivors xs = xs := by
    apply all_survive
    intro x _
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [Params.result, nil, hb, correct, ite_eq_left (show CVP.FixedMoves.index d.B d.t [] x = 0 from rfl)]
  exact ⟨by rw [r.after.count, all], all ▸ r.output⟩

end Execution

/-- Empty input has no visit. Its instruction and time bounds are
independent of the correction cost even at arbitrary capacity. -/
theorem empty_batch (r : Execution d P p q [] s z k) :
    k ≤ 7 ∧ z.time ≤ s.time + 7*d.unit ∧ z.mem 107 = 0 ∧
    z.mem 105 = ↑p ∧ z.mem 106 = ↑q ∧ z.mem 28 = ↑d.cap ∧
    ∀ j ≤ k, ∀ y ∈ (run P j s).support, ∀ i, 258 ≤ i → y.mem i = s.mem i := by
  have len : d.N = 0 := r.length.symm
  have steps := r.steps
  have time := r.time
  rw [d.cost_eq.1, len, Nat.zero_mul, Nat.add_zero] at steps
  rw [d.cost_eq.2, len, Nat.zero_mul, Nat.add_zero] at time
  refine ⟨steps, time, r.after.count, by simpa using r.after.source,
    by simpa [Params.survivors, CVP.NearTable.survivors] using r.after.dest,
    r.ready.fuel, ?_⟩
  obtain ⟨i, u, j, rfl, path, tail⟩ := r.parts
  have wr : WritePrefix P s (i+j) initSet := by
    have history := tail.visits
    cases history with
    | nil zero guard stop =>
      have parts := loop_parts (d := d) (P := P) (by
        have code := r.code.right
        rw [fragment_length, init_size, r.entry] at code
        exact code)
      have off : u.mem 104 = 0 := by simpa using zero.left
      have fetch : P[u.pc]? = some (.jmpPos 104 d.site) := guard.symm ▸ parts.1
      have room := r.start.high
      have := r.start.lower
      have := d.window_end
      have first : Segment d P u (testState 104 d.site u) 1 1 d.unit initSet := by
        apply Segment.jump path.live fetch (by unfold Params.site Params.limit; omega) (by omega)
        rw [off]
        exact Nat.zero_le _
      have exitPC : (testState 104 d.site u).pc = d.entry+6 := by
        simp [testState_pc, off, guard]
      have last : Segment d P (testState 104 d.site u)
          (testState 103 d.limit (testState 104 d.site u)) 1 1 d.unit initSet := by
        apply Segment.jump first.live (by rw [exitPC]; exact parts.2.1) le_rfl (by omega)
        change bits (u.mem 103) ≤ _
        rw [zero.one]
        exact address_word (i := 1) (by omega)
      exact writePrefix_append path.law path.writes (first.join last).writes
  intro j hj y hy a ha
  exact wr.frame j hj y hy a (by rw [initSet, mem_rg]; omega)

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.Execution.zero_cap
#print axioms CVPRelease.CorrBatch.Execution.zero_dimension
#print axioms CVPRelease.CorrBatch.Execution.no_moves
#print axioms CVPRelease.CorrBatch.empty_batch
