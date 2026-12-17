import ExactCVP.ReleaseTranscriptEval

/-!
# The joint signed block law

Each visited node uses the same closed solver, initialized independently on
that node's wire input for every repetition. The distribution and its
projection are defined even without a solver guarantee.
-/

namespace CVPRelease.Transcript

open LinftySVP.Algorithm
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open scoped ENNReal

variable {N : ℕ} {σ : Type}

noncomputable section

/-- All full states, grouped by decision and ordered as in the adaptive walk. -/
abbrev SignedRun (hN : 0 < N) (A B C : Edge N) :=
  Run (padSize N (height (encode A B C))) (Walk.signedTrial hN A B C).bits
    State (Option (Coord N))

variable (Z : Program) (T : ℕ → ℕ)

/-- Fresh executions of the original solver. The cost bound is `T P` and the
observation fuel is `T P + 1`. -/
def kernel (P k : ℕ) : StateKernel P State :=
  fun q => Vote.paths Z (Signed.wire q) (T P) (Vote.repetitions k)

theorem kernel_answers (P k : ℕ) :
    answers (fun s : State => s.mem) (kernel Z T P k) = Signed.oracle Z T P k := by
  funext q
  exact (Vote.repeated_eq_paths Z (Signed.wire q) (T P) (Vote.repetitions k)).symm

/-- A replacement kernel need only match the majority laws on legal inputs. -/
theorem signed_map_of_answers (hN : 0 < N) (A B C : Edge N)
    (mem : σ → ℕ → ℤ) (K : StateKernel (padSize N (height (encode A B C))) σ)
    (hk : ∀ q, Walk.Valid q → (K q).map (Vote.pathVote mem) =
      Signed.oracle Z T (padSize N (height (encode A B C)))
        (Signed.precision (height (encode A B C))) q) :
    (experiment mem K (Walk.signedTrial hN A B C)).map Run.result =
      Signed.law Z T hN A B C := by
  rw [experiment, PMF.map_bind, Signed.law, Walk.signedPMF, Walk.Experiment.eval]
  congr 1
  funext r
  rw [PMF.map_comp]
  exact eval_map_of_legal mem K _ hk (Walk.signed_legal hN A B C r)

/-- The multiplier, the visited queries with all their states, and the verified
result (including abort) are sampled together. -/
def joint (hN : 0 < N) (A B C : Edge N) : PMF (SignedRun hN A B C) :=
  let h := height (encode A B C)
  experiment (fun s : State => s.mem) (kernel Z T (padSize N h) (Signed.precision h))
    (Walk.signedTrial hN A B C)

/-- The result marginal, with no accuracy, time, or halting premise. -/
theorem joint_map (hN : 0 < N) (A B C : Edge N) :
    (joint Z T hN A B C).map Run.result = Signed.law Z T hN A B C :=
  signed_map_of_answers Z T hN A B C (fun s : State => s.mem)
    (kernel Z T _ (Signed.precision (height (encode A B C))))
    (fun q _ => congrFun (kernel_answers Z T _ _) q)

/-- The initial draw remains uniform when the later record is forgotten. -/
theorem joint_multiplier (hN : 0 < N) (A B C : Edge N) :
    (joint Z T hN A B C).map Run.multiplier =
      Walk.uniform (Nat.two_pow_pos (Walk.multiplierBits N (height (encode A B C)))) :=
  experiment_multiplier _ _ (Walk.signedTrial hN A B C)

/-- Point masses of the result are events of the full joint distribution. -/
theorem joint_result_mass (hN : 0 < N) (A B C : Edge N) (out : Option (Coord N)) :
    (joint Z T hN A B C).toOuterMeasure {u | u.result = out} =
      Signed.law Z T hN A B C out := by
  rw [← joint_map, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- Exact support, down to each individual RAM draw. It suffices to follow the
plan dictated by the recorded votes and supply possible draws of the right length. -/
theorem joint_support_iff (hN : 0 < N) (A B C : Edge N) (u : SignedRun hN A B C) :
    let h := height (encode A B C)
    let P := padSize N h
    u ∈ (joint Z T hN A B C).support ↔
      ((Walk.signedTrial hN A B C).plan u.multiplier).Trace
        (u.batches.map (Batch.reply fun s => s.mem)) u.result ∧
      ∀ x ∈ u.batches, x.states.length = Vote.repetitions (Signed.precision h) ∧
        ∀ s ∈ x.states, s ∈ (execute Z (Signed.wire x.query) (T P + 1)).support := by
  simp only [joint, experiment_support_iff, kernel, Vote.mem_paths_iff]

/-- On any structurally consistent record, the point probability is the uniform
multiplier mass times one factor per original execution. A single impossible
state makes the product zero. Queries may repeat or depend on earlier votes. -/
theorem joint_mass (hN : 0 < N) (A B C : Edge N) (u : SignedRun hN A B C)
    (tr : ((Walk.signedTrial hN A B C).plan u.multiplier).Trace
      (u.batches.map (Batch.reply fun s => s.mem)) u.result)
    (sizes : ∀ x ∈ u.batches,
      x.states.length = Vote.repetitions (Signed.precision (height (encode A B C)))) :
    let h := height (encode A B C)
    let P := padSize N h
    joint Z T hN A B C u = (↑(2 ^ Walk.multiplierBits N h : ℕ) : ℝ≥0∞)⁻¹ *
      (u.batches.map fun x =>
        (x.states.map (execute Z (Signed.wire x.query) (T P + 1))).prod).prod := by
  intro h P
  dsimp only [joint]
  rw [experiment_mass _ _ _ _ tr]
  refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left ?_))
  intro x hx
  dsimp only [kernel]
  rw [← sizes x hx]
  exact Vote.paths_product _ _ _ _

end

#print axioms kernel_answers
#print axioms signed_map_of_answers
#print axioms joint_map
#print axioms joint_multiplier
#print axioms joint_result_mass
#print axioms joint_support_iff
#print axioms joint_mass

end CVPRelease.Transcript
