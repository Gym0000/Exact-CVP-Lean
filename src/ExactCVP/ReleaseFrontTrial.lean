import ExactCVP.ReleaseFrontLoop

/-!
# One finite original-lattice tree with a random shear

The shear travels with its ordered batch. The same matrix determines both the
mark sampler and every pairing key. The exception predicate is used only in
the probability proof.
-/

namespace CVPRelease.Front

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream CVP.ParityMass
open CVP.GaussianMass CVP.NetMass GDD.Prob

variable {d m n k N w a₀ B : ℕ}

section Length

variable {G : Type*} [AddCommGroup G]
    (e : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (b : G ≃+ Vec n)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (a₀ w : ℕ)

theorem one_length (r : Run d m N n) : (one e b order a₀ w r).length ≤ cap a₀ d w :=
  runTree_length _ _ _ _ _

/-- Deterministic bound, even for malformed routes, long batches and bad matrices. -/
theorem roots_length (h : List (Run d m N n)) :
    (roots e b order a₀ w h).length ≤ h.length * cap a₀ d w :=
  runForest_length _ _ _ _ _

end Length

noncomputable section

/-- Each arrival draws a fresh mark seed and all of its own routing digits. -/
def batch (N d k w : ℕ) [NeZero N] (f : Bits B → Vec n) : PMF (Cover.Batch N n) :=
  Poisson.iid (Poisson.routed N ((Poisson.uniform (Bits B)).map f) k) (arrivals n d w)

/-- The outer draw is uniform over all matrices, including singular matrices. -/
def trial (N k w : ℕ) [NeZero N] (sample : Sampler d m n B) : PMF (Run d m N n) :=
  (Poisson.uniform (Maps (15*d) m)).bind fun M =>
    (batch N d k w (sample M)).map (Prod.mk M)

section Average

variable {ι α : Type*} [Fintype ι] [Nonempty ι]

theorem uniform_finset (S : Finset ι) :
    eventProb (Poisson.uniform ι) S = (S.card : ℝ) / Fintype.card ι := by
  classical
  rw [eventProb_eq_tsum, tsum_fintype, Finset.sum_indicator_subset _ (Finset.subset_univ S)]
  simp only [Poisson.uniform, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- A common, arbitrary exceptional event. The conditional law on that event
can be arbitrary, and the test may use the draw itself. -/
theorem average_lower (bad : Set ι) (K : ι → PMF α) (D : Set α) {p : ℝ}
    (good : ∀ i ∉ bad, p ≤ eventProb (K i) D) :
    (1 - eventProb (Poisson.uniform ι) bad) * p ≤
      eventProb ((Poisson.uniform ι).bind K) D := by
  classical
  rw [← eventProb_compl, eventProb_eq_tsum, eventProb_bind, tsum_fintype, tsum_fintype,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ bad
  · rw [Set.indicator_of_notMem (show i ∉ badᶜ from fun h => h hi), zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (eventProb_nonneg ..)
  · rw [Set.indicator_of_mem (show i ∈ badᶜ from hi)]
    exact mul_le_mul_of_nonneg_left (good i hi) ENNReal.toReal_nonneg

end Average

variable {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (b : L ≃+ Vec n)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) {s : ℝ} (t : E)

/-- A witness for correction, in the original coefficient coordinates. -/
def Hit (v : L) (s : ℝ) (d : ℕ) (xs : List (Vec n)) : Prop :=
  ∃ z ∈ xs, ∃ a : L, z = b v + (2 : ℕ) • b a ∧ Q s (a:E) ≤ 19*d/3

theorem hit_iff (v : L) (xs : List (Vec n)) :
    Hit b v s d xs ↔ ∃ z ∈ xs, Reference.good b v s d z := by
  simp only [Hit, Reference.good, Neighborhood.mem_coefficients_iff]
  refine exists_congr fun z => and_congr_right fun _ => exists_congr fun a => ?_
  rw [← b.injective.eq_iff (a := v + (2 : ℕ) • a) (b := b.symm z), map_add,
    map_nsmul, AddEquiv.apply_symm_apply, eq_comm, and_comm]

variable [NeZero N] (sample : Sampler d m n B)

/-- For any fixed matrix, even an exceptional one, the event on the executed
tree has exactly the hit probability of the frozen routed trial. -/
theorem conditional_hit (v : L) (M : Maps (15*d) m) :
    eventProb ((batch N d k w (sample M)).map (Prod.mk M))
      {r | Hit b v s d (one e b order a₀ w r)} =
      TreeHit.hit (N:=N) e M b order v s k a₀ w (sample M) := by
  rw [eventProb_map]
  simp only [Set.preimage_ofPred_eq, hit_iff, one_eq_capped]
  rfl

/-- Exact average over the entire binary matrix space. -/
theorem trial_hit (v : L) :
    eventProb (trial N k w sample) {r | Hit b v s d (one e b order a₀ w r)} =
      (∑ M, TreeHit.hit (N:=N) e M b order v s k a₀ w (sample M)) /
        Fintype.card (Maps (15*d) m) := by
  rw [trial, eventProb_bind, tsum_fintype]
  simp only [conditional_hit, Poisson.uniform, PMF.ofFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, div_eq_mul_inv]
  exact mul_comm ..

/-- Generic averaging interface for a single shear predicate, independent of v. -/
theorem single_of_exceptional (bad : Set (Maps (15*d) m)) (v : L)
    (good : ∀ M ∉ bad, 1/16 ≤ TreeHit.hit (N:=N) e M b order v s k a₀ w (sample M)) :
    (1 - eventProb (Poisson.uniform _) bad) * (1/16) ≤
      eventProb (trial N k w sample) {r | Hit b v s d (one e b order a₀ w r)} := by
  apply average_lower bad
  intro M hM
  rw [conditional_hit]
  exact good M hM

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- Precision is required only off the single exceptional set of binary shears. -/
def Precise (hs : 0 < s) (k w : ℕ) : Prop :=
  ∀ M ∉ BinaryShear.bad L e s (ParityLift.defect d),
    (arrivals n d w : ℝ) * tvDist (TreeHit.leaf e M b t hs (k+1))
      ((Poisson.uniform (Bits B)).map (sample M)) ≤ 1/16

theorem exceptional_le_half (hd : 2 ≤ d) (hs : 0 < s) (lower : 16*(d:ℝ) ≤ logRatio L s) :
    eventProb (Poisson.uniform (Maps (15*d) m))
      (BinaryShear.bad L e s (ParityLift.defect d)) ≤ 1/2 := by
  rw [uniform_finset]
  refine (ParityLift.exceptional_fraction L e hs lower).trans ((Slack.defect_le_dyadic d).trans ?_)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_self_pow₀ (by norm_num) (by omega))

/-- The original call, without conditioning on the matrix or asking for any
approximation on exceptional matrices. -/
theorem single (v : L) (hk : 3 ≤ k) (hN : N = 4^(k+1))
    (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d) (hs : 0 < s)
    (lower : 16*(d:ℝ) ≤ logRatio L s) (upper : logRatio L s ≤ 17*(d:ℝ))
    (output : ratio L (-t) s ≤ (2:ℝ)^a₀)
    (near : Neighborhood.excess (offset L (-t)) s (-t + v) ≤ d)
    (prec : Precise e b t sample hs k w) :
    1/32 ≤ eventProb (trial N k w sample) {r | Hit b v s d (one e b order a₀ w r)} := by
  refine le_trans ?_ (single_of_exceptional e b order sample
    (BinaryShear.bad L e s (ParityLift.defect d)) v fun M hM =>
      TreeHit.original e M b order t v hk hN hw hd hs lower upper hM output near
        (sample M) (prec M hM))
  linarith only [exceptional_le_half e (by omega) hs lower]

end
end CVPRelease.Front
