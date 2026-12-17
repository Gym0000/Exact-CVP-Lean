import ExactCVP.ReleaseTreeHit

/-! # The two quantitative uses of one length-capped tree -/
noncomputable section
namespace CVPRelease.TreeHit
open CVP CVP.BinaryFiber CVP.CircleKeys CVP.IntegerAveraging CVP.RankGap CVP.ParityMass
open CVP.Parameters CVP.GaussianMass GDD.Prob
open scoped Classical

variable {d m n k N w a₀ : ℕ} {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    {s : ℝ} (t : E) (v : L)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem growth (hs : 0 < s) (lower : 16*(d:ℝ) ≤ logRatio L s) :
    ((2:ℝ)^d)^16 ≤ mass (L:Set E) s / mass (L:Set E) (s/2) := by
  rw [← pow_mul, Nat.mul_comm, ← expTwo_nat]
  push_cast
  refine (expTwo_le lower).trans_eq ?_
  rw [expTwo, logRatio, Real.rpow_logb (by norm_num) (by norm_num)
    (div_pos (mass_pos (finite_mass L hs)) (mass_pos (finite_mass L (half_pos hs))))]

/-- The good-shear event is simultaneous for all targets and all calls
at these levels. The sampler has the actual finite bit type. -/
theorem original [NeZero N] (hk : 3 ≤ k) (hN : N = 4^(k+1))
    (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d) (hs : 0 < s)
    (lower : 16*(d:ℝ) ≤ logRatio L s) (upper : logRatio L s ≤ 17*(d:ℝ))
    (shear : M ∉ BinaryShear.bad L e s (ParityLift.defect d))
    (output : ratio L (-t) s ≤ (2:ℝ)^a₀)
    (near : Neighborhood.excess (offset L (-t)) s (-t + v) ≤ d)
    {B : ℕ} (sample : (Fin B → Bool) → Vec n)
    (prec : ((2^(n-d+4*w):ℕ):ℝ) *
      tvDist (leaf e M b t hs (k+1)) ((Poisson.uniform (Fin B → Bool)).map sample) ≤ 1/16) :
    1/16 ≤ hit (N:=N) e M b order v s k a₀ w sample := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hu : 1/(2:ℝ)^w ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_le_pow₀ (by norm_num))
  refine finite e M b order t v hk hN hw hs (growth hs lower)
    (Slack.tree_bounds L e M (by omega) hd hs shear) output
    hu le_rfl ?_ sample prec
  refine le_trans ?_ (Neighborhood.quantitative_of_logRatio L hs (by omega) hn upper (-t) v near)
  rw [le_div_iff₀ (by positivity), one_mul, hN, Nat.cast_pow, Nat.cast_ofNat,
    show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable (e₀ : L ≃+ ((Fin (15*0) ⊕ Fin m) → ℤ)) (M₀ : Maps (15*0) m)
    (order₀ : Fin n ≃ Fin (15*0) ⊕ Fin m)

/-- In the auxiliary lattice the same assertion bounds the probability
of the specified single coefficient vector, including ties. -/
theorem projection [NeZero N] (hk : 3 ≤ k) (hN : N = 4^(k+1))
    (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hs : 0 < s)
    (light : 2 * N * mass (L:Set E) s ≤ (2:ℝ)^w)
    (near : Neighborhood.excess (offset L (-t)) s (-t + v) ≤ 1)
    {B : ℕ} (sample : (Fin B → Bool) → Vec n)
    (prec : ((2^(n+4*w):ℕ):ℝ) *
      tvDist (leaf (d:=0) e₀ M₀ b t hs (k+1)) ((Poisson.uniform (Fin B → Bool)).map sample) ≤
        1/(2:ℝ)^w/16) :
    1/(2:ℝ)^w/16 ≤ hit (N:=N) (d:=0) e₀ M₀ b order₀ v s k n w sample := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hu : 1/(2:ℝ)^w ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_le_pow₀ (by norm_num))
  have hg : ((2:ℝ)^0)^16 ≤ mass (L:Set E) s / mass (L:Set E) (s/2) := by
    rw [pow_zero, one_pow, le_div_iff₀ (mass_pos (finite_mass L (half_pos hs))), one_mul,
      ← double_mass]
    exact mass_mono (finite_mass L hs) (double_quotient L).sub
  have hr := (Discrete.parity L hs (-t)).2
  rw [Grid.rank_of_coords L b] at hr
  refine finite (d:=0) e₀ M₀ b order₀ t v hk hN hw hs hg
    (Slack.tree_bounds_aux L e₀ M₀ _ _) hr le_rfl
    hu ?_ sample prec
  simpa only [pow_zero, one_pow] using Neighborhood.projection_lower L hs hn light (-t) v near

end CVPRelease.TreeHit
