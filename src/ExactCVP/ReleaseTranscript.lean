import ExactCVP.ReleaseSigned
import ExactCVP.ReleaseTranscriptLaw

/-!
# Signed block trials with full RAM transcripts

`triangle_joint` gives a single time function and rate constant for all signed
blocks. Every supported record, including an abort or an incorrect result,
obeys the resource bounds. The charges refer solely to the original solver
executions in that record. No caller implementation is assumed.
-/

namespace CVPRelease.Transcript

open LinftySVP.Algorithm
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open scoped ENNReal

variable {P bits N : ℕ} {σ α : Type}

/-- All solver calls in execution order, with repetitions and duplicate states retained. -/
def Run.states (u : Run P bits σ α) : List σ :=
  u.batches.flatMap Batch.states

theorem Run.states_length (u : Run P bits σ α) {L : ℕ}
    (len : ∀ x ∈ u.batches, x.states.length = L) :
    u.states.length = u.batches.length * L := by
  have sizes : u.batches.map (fun x => x.states.length) = u.batches.map (fun _ => L) :=
    List.map_congr_left len
  rw [Run.states, List.length_flatMap, sizes, List.map_const', List.sum_const_nat]

noncomputable section

/-- The trace uses the majority of each actual batch. Each path certificate
refers to its own query and states, with no condition on the output memory. -/
structure Bounds (Z : Program) (T : ℕ → ℕ) (hN : 0 < N) (A B C : Edge N)
    (u : SignedRun hN A B C) : Prop where
  trace : ((Walk.signedTrial hN A B C).plan u.multiplier).Trace
    (u.batches.map (Batch.reply fun s => s.mem)) u.result
  batch : ∀ x ∈ u.batches, Walk.Valid x.query ∧
    Vote.PathBounds Z (Signed.wire x.query) (T (padSize N (height (encode A B C))))
      (Vote.repetitions (Signed.precision (height (encode A B C)))) (fun _ => True) x.states
  queries : u.batches.length ≤ 28 * height (encode A B C)
  count : u.states.length =
    u.batches.length * Vote.repetitions (Signed.precision (height (encode A B C)))
  calls : u.states.length ≤
    28 * height (encode A B C) * Vote.repetitions (Signed.precision (height (encode A B C)))
  totalTime : (u.states.map fun s => s.time).sum ≤
    u.states.length * T (padSize N (height (encode A B C)))
  each : ∀ s ∈ u.states, s.halted = true ∧ s.time ≤ T (padSize N (height (encode A B C))) ∧
    s.peak ≤ T (padSize N (height (encode A B C)))

variable {Z : Program} {T : ℕ → ℕ}

/-- Pathwise legality and costs for the states in the actual draw. This proof
uses no accuracy, hash quality, or optimality assertion about the visited path. -/
theorem joint_bounds (calls : Signed.Calls Z T) (hN : 0 < N) (A B C : Edge N)
    {u : SignedRun hN A B C} (hu : u ∈ (joint Z T hN A B C).support) :
    Bounds Z T hN A B C u := by
  let h := height (encode A B C)
  let P := padSize N h
  let L := Vote.repetitions (Signed.precision h)
  obtain ⟨tr, full⟩ := (joint_support_iff Z T hN A B C u).mp hu
  have batch : ∀ x ∈ u.batches, Walk.Valid x.query ∧
      Vote.PathBounds Z (Signed.wire x.query) (T P) L (fun _ => True) x.states := by
    intro x hx
    have legal := tr.valid (Walk.signed_legal hN A B C u.multiplier)
      (x.reply fun s => s.mem) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    obtain ⟨_, _, cert⟩ := calls P x.query legal
    exact ⟨legal, cert.allPaths L x.states ((Vote.mem_paths_iff ..).mpr (full x hx))⟩
  have each : ∀ s ∈ u.states, s.halted = true ∧ s.time ≤ T P ∧ s.peak ≤ T P := by
    intro s hs
    obtain ⟨x, hx, hxs⟩ := List.mem_flatMap.mp hs
    obtain ⟨_, halt, ht, hp, _⟩ := (batch x hx).2.each s hxs
    exact ⟨halt, ht, hp⟩
  have nq : u.batches.length ≤ 28 * h := by
    simpa only [List.length_map] using
      tr.length_le.trans (Walk.signed_query_bound hN A B C u.multiplier)
  have count := u.states_length (L := L) fun x hx => (full x hx).1
  refine ⟨tr, batch, nq, count, count.le.trans (Nat.mul_le_mul_right L nq), ?_, each⟩
  have cost := List.sum_le_length_nsmul (u.states.map fun s => s.time) (T P) (by
    intro n hn
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
    exact (each s hs).2.1)
  simpa only [List.length_map, smul_eq_mul] using cost

/-- The worst-case time budget follows from the sharper bound by the actual count. -/
theorem Bounds.time_bound {hN : 0 < N} {A B C : Edge N} {u : SignedRun hN A B C}
    (b : Bounds Z T hN A B C u) :
    let h := height (encode A B C)
    (u.states.map fun s => s.time).sum ≤
      28 * h * Vote.repetitions (Signed.precision h) * T (padSize N h) :=
  b.totalTime.trans (Nat.mul_le_mul_right _ b.calls)

/-- Imposing all resource and replay conditions preserves every result mass,
including the probability of aborting or returning a noncanonical point. -/
theorem bounded_result_mass (calls : Signed.Calls Z T) (hN : 0 < N) (A B C : Edge N)
    (out : Option (Coord N)) :
    (joint Z T hN A B C).toOuterMeasure {u | Bounds Z T hN A B C u ∧ u.result = out} =
      Signed.law Z T hN A B C out := by
  rw [← joint_result_mass]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext u
  exact ⟨fun hu => ⟨hu.1.2, hu.2⟩, fun hu => ⟨⟨joint_bounds calls hN A B C hu.2, hu.1⟩, hu.2⟩⟩

/-- The fixed point is chosen by the input alone, with least-label tie breaking. -/
theorem joint_hit (calls : Signed.Calls Z T) (hN : 0 < N) (A B C : Edge N) :
    let p := decode hN (minimum (encode A B C) 0)
    Walk.First A B C p ∧
      2/3 ≤ ((joint Z T hN A B C).toOuterMeasure {u | u.result = some p}).toReal := by
  intro p
  rw [joint_result_mass]
  exact calls.hit hN A B C

/-- Joint success in the probability type of `Spec.Trial`. The event includes
both the fixed canonical answer and all resource certificates. -/
theorem joint_success (calls : Signed.Calls Z T) (hN : 0 < N) (A B C : Edge N) :
    let p := decode hN (minimum (encode A B C) 0)
    Walk.First A B C p ∧ (2 : ℝ≥0∞) / 3 ≤ (joint Z T hN A B C).toOuterMeasure
      {u | Bounds Z T hN A B C u ∧ u.result = some p} := by
  intro p
  obtain ⟨first, hit⟩ := calls.hit hN A B C
  refine ⟨first, ?_⟩
  rw [bounded_result_mass calls, ← ENNReal.toReal_le_toReal (by finiteness)
    ((Signed.law Z T hN A B C).apply_ne_top _)]
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using hit

/-- A single closed triangle solver and a uniform rate suffice for the full
joint law. The same `T` is used in every draw, its cost, and its peak bound. -/
theorem triangle_joint {δ : ℝ} (hz : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ)^((3 : ℝ) - δ)) ∧
      Signed.Calls Z T ∧
      ∀ {N : ℕ} (hN : 0 < N) (A B C : Edge N),
        let p := decode hN (minimum (encode A B C) 0)
        Walk.First A B C p ∧
        2/3 ≤ ((joint Z T hN A B C).toOuterMeasure {u | u.result = some p}).toReal ∧
        ∀ u ∈ (joint Z T hN A B C).support, Bounds Z T hN A B C u := by
  obtain ⟨T, K, hK, rate, calls⟩ := Signed.calls_of_triangle Z hz
  refine ⟨T, K, hK, rate, calls, ?_⟩
  intro N hN A B C p
  obtain ⟨best, hit⟩ := joint_hit calls hN A B C
  exact ⟨best, hit, fun _ hu => joint_bounds calls hN A B C hu⟩

end

#print axioms Run.states
#print axioms Run.states_length
#print axioms joint_bounds
#print axioms Bounds.time_bound
#print axioms bounded_result_mass
#print axioms joint_hit
#print axioms joint_success
#print axioms triangle_joint

end CVPRelease.Transcript
