import ExactCVP.ReleaseRepeatRun

/-!
# Boosting at the physical return point

The fuel parameter of the solver is independent of the absolute placement
and the requested accuracy. The resource and success events refer to the
same host exits, including the last counter test and comparison.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm Guest CVPRelease.Flow
open scoped ENNReal

variable {H G : Program} {F p L T k : ℕ} {s : State} {x : List Bool}
    {total : Memory → Prop} {b : Bool} {μ : PMF (Exit Bool)}

theorem Run.error (h : Run H G F p L s x T μ) (b : Bool) :
    μ.toOuterMeasure {y | y.state.mem 229 ≠ Verdict.word b} =
      Vote.error (Vote.repeated G x T L) b := by
  rw [Vote.error_eq_event, ← h.law, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext y
  by_cases hy : y ∈ μ.support
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, Set.mem_preimage, (h.valid y hy).bit,
      Verdict.word_injective.eq_iff]
  · simp [hy]

theorem Run.tail (h : Run H G F p L s x T μ)
    (spec : Spec.Trial G x T total (fun m => Spec.Stores m [b])) :
    μ.toOuterMeasure {y | y.state.mem 229 ≠ Verdict.word b} ≤
      ((4 : ℝ≥0∞) / 3) ^ L / 2 ^ ((L+1)/2) := by
  rw [h.error]
  exact Vote.repeated_tail spec L

/-- Both the bad event and the joint live, bounded, correct event are
measured on the actual physical segment. -/
structure Boosted (H G : Program) (F p k : ℕ) (s : State) (x : List Bool) (T : ℕ)
    (b : Bool) (μ : PMF (Exit Bool)) : Prop where
  run : Run H G F p (Vote.repetitions k) s x T μ
  law : μ.map Verdict.registerBit = Vote.boosted G x T k
  error : μ.toOuterMeasure {y | y.state.mem 229 ≠ Verdict.word b} ≤ 1 / 2 ^ k
  success : 1 - 1 / 2 ^ k ≤ μ.toOuterMeasure
    {y | End G F p (Vote.repetitions k) T s x y ∧ y.state.mem 229 = Verdict.word b}

theorem boosted (pl : Placed H s.pc (code s.pc G))
    (st : Start F p (Vote.repetitions k) s x)
    (spec : Spec.Trial G x T total (fun m => Spec.Stores m [b])) :
    ∃ μ, Boosted H G F p k s x T b μ := by
  obtain ⟨μ, h⟩ := repeat_call pl st spec
  refine ⟨μ, h, h.answer, ?_, ?_⟩
  · rw [h.error]
    exact Vote.boosted_error spec k
  · rw [h.mass]
    exact Vote.boosted_success spec k

theorem Boosted.timeBound (h : Boosted H G F p k s x T b μ) {y : Exit Bool} (hy : y ∈ μ.support) :
    y.state.time ≤ s.time + Vote.repetitions k * (BoolCall.time F (callPC s.pc) G.length
      x.length T + 246 + 9 * Nat.log 2 (Vote.repetitions k) +
      4 * addressBits (endPC s.pc G.length) + addressBits p) :=
  (h.run.valid y hy).timeBound.trans
    (Nat.add_le_add_left (time_linear _ _ _ _ _ _ _ (by unfold Vote.repetitions; omega)) _)

/-- The same solver time function and constant work for every host,
every legal input, both truth values and all precision parameters. -/
theorem triangle {δ : ℝ} (hz : Spec.Triangle G δ) :
    ∃ (τ : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ n : ℕ, 2 ≤ n → (τ n : ℝ) ≤ K * (n : ℝ) ^ ((3 : ℝ) - δ)) ∧
      (∀ n k : ℕ, 2 ≤ n → ((Vote.repetitions k * τ n : ℕ) : ℝ) ≤
        (Vote.repetitions k : ℝ) * K * (n : ℝ) ^ ((3 : ℝ) - δ)) ∧
      ∀ (n : ℕ) (A B C : Spec.Edge n), 2 ≤ n →
        Spec.Bounded A → Spec.Bounded B → Spec.Bounded C →
        ∃ b : Bool, (b = true ↔ Spec.Zero A B C) ∧
          ∀ (H : Program) (s : State) (F p k : ℕ),
            Placed H s.pc (code s.pc G) →
            Start F p (Vote.repetitions k) s (Spec.zwtBits A B C) →
            ∃ μ, Boosted H G F p k s (Spec.zwtBits A B C) (τ n) b μ := by
  obtain ⟨τ, K, pos, rate, scaled, solve⟩ := Vote.triangle_uniform hz
  refine ⟨τ, K, pos, rate, scaled, ?_⟩
  intro n A B C hn ha hb hc
  obtain ⟨b, truth, cert⟩ := solve n A B C hn ha hb hc
  exact ⟨b, truth, fun _ _ _ _ _ pl st => boosted pl st cert.trial⟩

#print axioms Run.tail
#print axioms boosted
#print axioms Boosted.timeBound
#print axioms triangle

end CVPRelease.Repeat
