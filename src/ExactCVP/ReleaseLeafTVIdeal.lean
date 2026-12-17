import ExactCVP.ReleaseLeafTVBounds

/-!
# Disintegration of the full leaf law

The target is defined by a single normalization over the product. Its
disintegration uses the true fiber totals. The full proposal instead uses
the original suffix weights and the supplied reverse draw.
-/

noncomputable section

namespace CVPRelease.LeafTV

open GDD.Prob

variable {P Z : Type*}

theorem Weights.mass_mul_total (W : Weights P) (p : P) :
    (W.pmf p).toReal * (∑' q, W.w q) = W.w p := by
  rw [W.mass, div_mul_cancel₀ _ W.total_pos.ne']

namespace ReverseLaw

variable (R : ReverseLaw P Z) (W : Weights P)

/-- The unnormalized ideal joint mass on the entire product. -/
def idealMass (x : P × Z) : ℝ := W.w x.1 * R.f x.1 x.2

/-- The unnormalized marginal includes the sum over the fiber. -/
def marginalMass (p : P) : ℝ := W.w p * R.fiberTotal p

theorem idealMass_nonneg (x : P × Z) : 0 ≤ R.idealMass W x :=
  mul_nonneg (W.nonneg _) (R.f_nonneg _ _)

theorem marginalMass_nonneg (p : P) : 0 ≤ R.marginalMass W p :=
  mul_nonneg (W.nonneg p) (R.fiber_pos p).le

theorem sum_fiber (p : P) : (∑' z, R.idealMass W (p, z)) = R.marginalMass W p := by
  simp only [idealMass, marginalMass, fiberTotal, tsum_mul_left]

theorem marginal_summable : Summable (R.marginalMass W) :=
  Summable.of_nonneg_of_le (R.marginalMass_nonneg W)
    (fun p => mul_le_mul_of_nonneg_left (R.fiber_bounds p).2 (W.nonneg p))
    (W.summable.mul_right (R.D * (1 + R.ε)))

theorem ideal_summable : Summable (R.idealMass W) := by
  apply (summable_prod_of_nonneg (f := R.idealMass W) (R.idealMass_nonneg W)).2
  refine ⟨fun p => (R.fiber_summable p).mul_left (W.w p), ?_⟩
  simpa only [R.sum_fiber W] using
    (show Summable (R.marginalMass W) from R.marginal_summable W)

theorem total_eq : (∑' x, R.idealMass W x) = ∑' p, R.marginalMass W p := by
  rw [(R.ideal_summable W).tsum_prod]
  exact tsum_congr (R.sum_fiber W)

theorem marginal_bounds (p : P) :
    (W.pmf p).toReal * (((∑' q, W.w q) * R.D) * (1 - R.ε)) ≤ R.marginalMass W p ∧
    R.marginalMass W p ≤ (W.pmf p).toReal * (((∑' q, W.w q) * R.D) * (1 + R.ε)) := by
  have scale (a : ℝ) :
      (W.pmf p).toReal * (((∑' q, W.w q) * R.D) * a) = W.w p * (R.D * a) := by
    rw [mul_assoc (∑' q, W.w q), ← mul_assoc, W.mass_mul_total]
  rw [scale, scale, marginalMass]
  exact ⟨mul_le_mul_of_nonneg_left (R.fiber_bounds p).1 (W.nonneg p),
    mul_le_mul_of_nonneg_left (R.fiber_bounds p).2 (W.nonneg p)⟩

theorem total_bounds :
    ((∑' p, W.w p) * R.D) * (1 - R.ε) ≤ ∑' x, R.idealMass W x ∧
    (∑' x, R.idealMass W x) ≤ ((∑' p, W.w p) * R.D) * (1 + R.ε) := by
  rw [R.total_eq W]
  exact sum_bounds W.pmf (R.marginal_summable W) (R.marginal_bounds W)

theorem total_pos : 0 < ∑' x, R.idealMass W x := by
  refine lt_of_lt_of_le ?_ (R.total_bounds W).1
  rw [mul_assoc]
  exact mul_pos W.total_pos R.lower_pos

/-- Normalize the full product, including all suffixes omitted from the table. -/
def idealWeights : Weights (P × Z) :=
  ⟨R.idealMass W, R.idealMass_nonneg W, R.total_pos W⟩

def ideal : PMF (P × Z) := (R.idealWeights W).pmf

theorem ideal_mass (p : P) (z : Z) :
    (R.ideal W (p, z)).toReal = W.w p * R.f p z / ∑' x, R.idealMass W x :=
  (R.idealWeights W).mass (p, z)

/-- The actual suffix marginal of the ideal law. -/
def marginal : Weights P :=
  ⟨R.marginalMass W, R.marginalMass_nonneg W, (R.total_eq W) ▸ R.total_pos W⟩

theorem marginal_mass (p : P) :
    ((R.marginal W).pmf p).toReal = W.w p * R.fiberTotal p / ∑' x, R.idealMass W x := by
  rw [R.total_eq W]
  exact (R.marginal W).mass p

/-- Disintegration holds at every atom with no division by the suffix weight. -/
theorem disintegrate :
    R.ideal W = joint (R.marginal W).pmf (fun p => (R.fiber p).pmf) := by
  apply PMF.ext
  rintro ⟨p, z⟩
  apply (ENNReal.toReal_eq_toReal_iff' ((R.ideal W).apply_ne_top _)
    ((joint _ _).apply_ne_top _)).mp
  rw [R.ideal_mass, joint_mass, R.marginal_mass, R.fiber_mass]
  field_simp [(R.fiber_pos p).ne', (R.total_pos W).ne']

theorem ideal_fst : (R.ideal W).map Prod.fst = (R.marginal W).pmf := by
  rw [R.disintegrate W, joint_fst]

/-- On supported suffixes the conditional mass is the ratio of joint to marginal. -/
theorem conditional_mass {p : P} (hp : p ∈ ((R.ideal W).map Prod.fst).support) (z : Z) :
    (R.ideal W (p, z)).toReal / (((R.ideal W).map Prod.fst) p).toReal =
      R.f p z / R.fiberTotal p := by
  rw [R.ideal_fst W] at hp ⊢
  have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hp)
    ((R.marginal W).pmf.apply_ne_top p)
  rw [R.disintegrate W, joint_mass, mul_div_cancel_left₀ _ hpos.ne', R.fiber_mass]

theorem tvDist_marginal_le : tvDist W.pmf (R.marginal W).pmf ≤ R.ε :=
  (R.marginal W).tvDist_le_of_bounds _ (mul_pos W.total_pos R.D_pos) (R.marginal_bounds W)

/-- The untruncated proposal needs just one comparison on the product. Thus
the marginal and conditional normalization errors do not have to be added. -/
theorem tvDist_full_le : tvDist (joint W.pmf R.draw) (R.ideal W) ≤ R.ε := by
  apply (R.idealWeights W).tvDist_le_of_bounds _ (mul_pos W.total_pos R.D_pos)
  rintro ⟨p, z⟩
  have scale (a : ℝ) :
      (joint W.pmf R.draw (p, z)).toReal * (((∑' q, W.w q) * R.D) * a) =
        W.w p * ((R.draw p z).toReal * (R.D * a)) := by
    rw [joint_mass, ← W.mass_mul_total p]
    ring
  rw [scale, scale]
  exact ⟨mul_le_mul_of_nonneg_left (R.atom_bounds p z).1 (W.nonneg p),
    mul_le_mul_of_nonneg_left (R.atom_bounds p z).2 (W.nonneg p)⟩

end ReverseLaw

end CVPRelease.LeafTV
