import ExactCVP.ReleaseScalarBoundsBlocks

/-!
# The local GDD law and its paths

The correspondence is exact for every numerator function. None of the
resource or representation bounds require a numerical rounding hypothesis.
-/

namespace CVPRelease.ScalarBounds

open GDD.Sampling

/-- Packing the actual independent GDD blocks and using the executable
runner gives exactly the specified sampler law. -/
theorem scalarSampler_eq_run {q : ℚ} (hq : 0 < q) (c : ℚ) (p h : ℕ) (a : ℤ → ℕ) :
    let d := ScalarDomain.shifted c
    let b := scalarCeilWidth q
    let T := scalarBudgetT (1 / 2 ^ p)
    scalarSampler d q (1 / 2 ^ p) h a =
      (GDD.Prob.iidList (scalarAttemptRoll (scalarIndexBits d b T) h) (scalarBudgetJ T)).map
        (fun us => (run q c p h a (us.map (fun u => packBlock h u.1.val u.2.val))).2) := by
  dsimp only
  rw [scalarSampler_eq_firstAccepted]
  apply PMF.ext
  intro k
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro us
  by_cases hu : us.length = scalarBudgetJ (scalarBudgetT (1 / 2 ^ p))
  · rw [run_eq hq, List.take_of_length_le hu.le]
  · simp only [GDD.Prob.iidList_apply, hu, ite_false, ite_self]

/-- All points of positive mass, including a possible timeout atom. -/
theorem sampler_support_bounds {q c : ℚ} {w p : ℕ} {k : ℤ} (hq : 0 < q)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hp : 1 ≤ p) (h : ℕ) (a : ℤ → ℕ)
    (hk : k ∈ (scalarSampler (.shifted c) q (1 / 2 ^ p) h a).support) :
    CandidateBounds q c w p k := by
  rw [scalarSampler_eq_run hq, PMF.mem_support_map_iff] at hk
  obtain ⟨us, _, rfl⟩ := hk
  exact (run_bounds hq hw hc hp h a _).2

/-- This also covers an attempted candidate which is later rejected by its coin. -/
theorem indexed_candidate_bounds {q c : ℚ} {w p i : ℕ} (hq : 0 < q)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (hi : i < scalarWindowCount (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) :
    CandidateBounds q c w p
      (scalarWindowValue (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) i) :=
  candidate_bounds hq hw hc hp (scalarWindowValue_mem hi)

/-- Counts actual attempts, the full blocks of their random bits, and the
entire supplied tape, even if success occurs in the first block. -/
theorem sampler_path_bounds {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) (a : ℤ → ℕ)
    (us : List (Fin (2 ^ scalarIndexBits (.shifted c) (scalarCeilWidth q)
      (scalarBudgetT (1 / 2 ^ p))) × Fin (2 ^ scalarBudgetCoinBits (1 / 2 ^ p))))
    (hu : us.length ≤ scalarBudgetJ (scalarBudgetT (1 / 2 ^ p))) :
    let d := ScalarDomain.shifted c
    let b := scalarCeilWidth q
    let T := scalarBudgetT (1 / 2 ^ p)
    let h := scalarBudgetCoinBits (1 / 2 ^ p)
    let r := firstAccepted (scalarAttemptBits d b T h a) d.mode us
    let L := scalarIndexBits d b T + h
    r.1 ≤ us.length ∧ us.length ≤ 774840978 * (p + 3) ^ 2 ∧
      r.1 * L ≤ us.length * L ∧ us.length * L ≤ tapeBound w p ∧
      CandidateBounds q c w p r.2 := by
  dsimp only
  have hr := firstAccepted_count_le (scalarAttemptBits (.shifted c) (scalarCeilWidth q)
    (scalarBudgetT (1 / 2 ^ p)) (scalarBudgetCoinBits (1 / 2 ^ p)) a) (ScalarDomain.shifted c).mode us
  have hk := (scalarSampler_path (.shifted c) q (1 / 2 ^ p) _ a us hu).2
  refine ⟨hr, ?_, Nat.mul_le_mul_right _ hr,
    (Nat.mul_le_mul_right _ hu).trans (tape_le _ hq hw hp), candidate_bounds hq hw hc hp hk⟩
  rw [scalarBudgetJ_dyadic] at hu
  exact hu

/-- A complete IID tape consists of exactly J fixed-width packed blocks. -/
theorem iid_tape_bounds {q : ℚ} {w p : ℕ} (c : ℚ) (hq : 0 < q) (hw : ratBits q ≤ w)
    (hp : 1 ≤ p)
    (us : List (Fin (2 ^ scalarIndexBits (.shifted c) (scalarCeilWidth q)
      (scalarBudgetT (1 / 2 ^ p))) × Fin (2 ^ scalarBudgetCoinBits (1 / 2 ^ p))))
    (hu : us ∈ (GDD.Prob.iidList (scalarAttemptRoll
      (scalarIndexBits (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)))
      (scalarBudgetCoinBits (1 / 2 ^ p))) (scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)))).support) :
    us.length = attempts p ∧
    (∀ u ∈ us, (packBlock (coinBits p) u.1.val u.2.val).size ≤ indexBits q c p + coinBits p) ∧
    us.length * (indexBits q c p + coinBits p) = tapeBits q c p ∧
    tapeBits q c p ≤ tapeBound w p := by
  have hl : us.length = attempts p := by
    rw [PMF.mem_support_iff, GDD.Prob.iidList_apply, scalarBudgetJ_dyadic] at hu
    by_contra hn
    exact hu (ite_eq_right hn)
  refine ⟨hl, ?_, by rw [hl, tapeBits], tapeBits_le c hq hw hp⟩
  intro u _
  apply pack_size
  · rw [indexBits_eq hq]
    exact u.1.isLt
  · rw [← scalarBudgetCoinBits_eq]
    exact u.2.isLt

end CVPRelease.ScalarBounds
