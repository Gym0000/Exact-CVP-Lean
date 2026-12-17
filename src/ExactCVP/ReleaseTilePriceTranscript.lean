import ExactCVP.ReleaseTilePriceWire

/-!
# Realized vote counts and repeated input lengths

A batch is charged once per recorded execution, including on an abort.
Counting queries, states and input bits does not require a solver guarantee.
The bound on elapsed time additionally uses the given solver's call bound.
-/

namespace CVPRelease.TilePrice

open CVP.Checks.AVW.Minimum LinftySVP.Algorithm Truncate Transcript

variable {p N w K : ℕ} {β : Type*} {Z : Program} {T : ℕ → ℕ} {δ θ : ℝ}

private theorem bits_le {σ : Type} {xs : List (Batch p σ)} {b : ℕ}
    (hlen : ∀ x ∈ xs, (Signed.wire x.query).length ≤ b) :
    (xs.map fun x => x.states.length * (Signed.wire x.query).length).sum ≤
      (xs.flatMap Batch.states).length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp hlen
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ first) (ih rest)

variable {hN : 0 < N} {j : Task N β} {r : SignedRun hN j.ab j.bc j.ca}

/-- The actual state count is an equality with the number of visited
decisions times the full vote count. Each decision uses a valid padded wire. -/
theorem joint_counts (hr : r ∈ (joint Z T hN j.ab j.bc j.ca).support) :
    let h := height (encode j.ab j.bc j.ca)
    let P := padSize N h
    r.batches.length ≤ 28 * h ∧
    (∀ x ∈ r.batches, Walk.Valid x.query ∧ x.states.length = 16 * (h.log2 + 13) ∧
      (Signed.wire x.query).length ≤ wireBound P P.size) ∧
    r.states.length = r.batches.length * (16 * (h.log2 + 13)) := by
  intro h P
  obtain ⟨tr, full⟩ := (joint_support_iff Z T hN j.ab j.bc j.ca r).mp hr
  refine ⟨?_, ?_, r.states_length fun x hx => (full x hx).1⟩
  · simpa only [List.length_map] using
      tr.length_le.trans (Walk.signed_query_bound hN j.ab j.bc j.ca r.multiplier)
  · intro x hx
    have valid := tr.valid (Walk.signed_legal hN j.ab j.bc j.ca r.multiplier)
      (x.reply fun s => s.mem) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    exact ⟨valid, (full x hx).1, wire_length_le valid⟩

/-- Sum the raw input lengths with their true multiplicities. The factor
outside the polynomial in the widths is quadratic in the original side. -/
theorem joint_input_bound (hw : TaskWidth w j)
    (hr : r ∈ (joint Z T hN j.ab j.bc j.ca).support) :
    r.states.length ≤ callBound (heightBound w N.size) ∧
      (r.batches.map fun x => x.states.length * (Signed.wire x.query).length).sum ≤
        callBound (heightBound w N.size) * wireBound (dilation w) (w + 3 + N.size) * N^2 := by
  obtain ⟨queries, each, count⟩ := joint_counts (j := j) hr
  have hh := task_height_le hw
  have calls : r.states.length ≤ callBound (heightBound w N.size) := by
    rw [count]
    exact (Nat.mul_le_mul_right _ queries).trans (calls_le hh)
  refine ⟨calls, ?_⟩
  rw [Nat.mul_assoc (callBound _)]
  exact (bits_le (xs := r.batches) fun x hx => (each x hx).2.2).trans
    (Nat.mul_le_mul calls (padded_wireBound hN hh))

/-- Elapsed time on every supported transcript, with no correctness or
non-abort condition on its result. -/
theorem joint_time_rate (calls : Signed.Calls Z T)
    (rate : ∀ p : ℕ, 2 ≤ p → (T p : ℝ) ≤ K * (p : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hw : TaskWidth w j)
    (hr : r ∈ (joint Z T hN j.ab j.bc j.ca).support) :
    (((r.states.map fun s => s.time).sum : ℕ) : ℝ) ≤
      coefficient K w N.size * (N : ℝ) ^ (3 - θ) := by
  have pay : (r.states.map fun s => s.time).sum ≤ j.fee T :=
    (joint_bounds calls hN j.ab j.bc j.ca hr).time_bound
  exact (Nat.cast_le.mpr pay).trans (task_fee_rate rate hθ hle hN hw)

#print axioms bits_le
#print axioms joint_counts
#print axioms joint_input_bound
#print axioms joint_time_rate

end CVPRelease.TilePrice
