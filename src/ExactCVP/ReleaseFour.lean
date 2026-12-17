import ExactCVP.ReleaseFiber
import CVP.GaussianRatio
import CVP.ParityMassDiscrete

/-!
# Reference mass of a root key modulo four

In lattice coordinates the key of `z` selects a translate of `4L`.
This is one parity class of the doubled lattice `2L`, whose centered
Gaussian mass at width `s` is the mass of `L` at width `s / 2`.

* `avg_digits_four_eq_bucket` computes the unrestricted weight of a key.
* `avg_childWeight_le` bounds each key after the root normalization.
* `avg_childWeight_le_zero_blocks` discharges the mass comparison when `d = 0`.
-/

namespace CVPRelease.Four

open CVP CVP.BinaryFiber CVP.IntegerAveraging
open CVP.PairMoments (avg equalKeys)
open CVP.ParityMass (energy bucket offset)
open scoped ENNReal

variable {d m n : ℕ}

/-- The key of a fixed vector selects exactly one translate of the
multiples of the modulus. The series can have infinite total mass. -/
theorem avg_digits {k : ℕ} (hk : k ≠ 0) (p : Vec n → ℝ≥0∞) (z : Vec n) :
    avg p (equalKeys (digits k) z) = ∑' v : Vec n, p (z + k • v) := by
  let f : Vec n → Vec n := fun v => z + k • v
  have inj : Function.Injective f := fun _ _ h => nsmul_right_injective hk (add_left_cancel h)
  have key (x : Vec n) : digits k z = digits k x ↔ x ∈ Set.range f := by
    rw [eq_comm, digits_eq_iff]
    exact exists_congr fun v => sub_eq_iff_eq_add'.trans eq_comm
  unfold avg
  refine (inj.tsum_eq ?_).symm.trans ?_
  · intro x hx
    rw [← key]
    by_contra h
    exact hx (by simp [equalKeys, h])
  · refine tsum_congr fun v => ?_
    rw [equalKeys, ite_eq_left ((key _).mpr (Set.mem_range_self v)), mul_one]

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : AddSubgroup E} (b : L ≃+ Vec n)

/-- Reindex a key modulo four by the doubled lattice. The extra factor
of two in the summand is the one in `ParityMass.bucket`. -/
theorem avg_digits_four_lattice (t : E) (F : E → ℝ≥0∞) (z : Vec n) :
    avg (fun y => F ((b.symm y : E) - t)) (equalKeys (digits 4) z) =
      ∑' k : GaussianMass.doubles L, F (-t + (b.symm z : E) + (2 : ℝ) • (k : E)) := by
  rw [avg_digits (by decide), ← b.toEquiv.tsum_eq, ← (GaussianMass.doubleEquiv L).tsum_eq]
  refine tsum_congr fun x => ?_
  change F ((b.symm (z + (2 * 2 : ℕ) • b x) : E) - t) = _
  rw [map_add, map_nsmul, AddEquiv.symm_apply_apply, AddSubgroup.coe_add,
    sub_eq_add_neg, add_comm _ (-t), ← add_assoc, mul_smul]
  simp only [AddSubgroup.coe_add, two_smul]
  rfl

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

private theorem doubles_discrete (L : AddSubgroup E) [DiscreteTopology L] :
    DiscreteTopology (GaussianMass.doubles L) :=
  DiscreteTopology.of_subset (s := (L : Set E)) (t := (GaussianMass.doubles L : Set E))
    inferInstance (GaussianMass.double_quotient L).sub

/-- The unrestricted Gaussian weight of one digit-four key, for any
positive width and any common offset. No child support is imposed. -/
theorem avg_digits_four_eq_bucket (t : E) {w : ℝ} (hw : 0 < w) (D : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (z : Vec n) :
    avg (fun y => ENNReal.ofReal (c * energy D w ((b.symm y : E) - t)))
        (equalKeys (digits 4) z) =
      ENNReal.ofReal (c * bucket (GaussianMass.doubles L) (-t + (b.symm z : E)) D w) := by
  let _ := doubles_discrete L
  have h := ParityMass.bucket_summable
    (ParityMass.Discrete.converges (GaussianMass.doubles L) hw (-t + (b.symm z : E)) D) 0
  simp only [AddSubgroup.coe_zero, add_zero] at h
  rw [avg_digits_four_lattice b t (fun x => ENNReal.ofReal (c * energy D w x)),
    bucket, ← tsum_mul_left]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hc (ParityMass.energy_pos ..).le)
    (h.mul_left c)).symm

/-- A translate by a lattice point uses the original minimum. The class
bound on the doubled lattice costs only the centered half-width mass. -/
theorem bucket_doubles_le (t : E) {s : ℝ} (hs : 0 < s) (u : L) :
    bucket (GaussianMass.doubles L) (-t + (u : E)) (offset L (-t)) (Real.sqrt 2 * s) ≤
      RankGap.mass (L : Set E) (s / 2) := by
  let _ := doubles_discrete L
  rw [← GaussianMass.double_mass]
  refine ParityMass.Discrete.class_upper _ hs _ _ fun i => ?_
  rw [add_assoc]
  exact ParityMass.offset_le L (-t)
    ⟨_, L.add_mem u.property ((GaussianMass.double_quotient L).sub i.property)⟩

end Lattice

section Child

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : AddSubgroup E} [DiscreteTopology L]
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n)

/-- Forgetting the child support can only increase the key mass. This
estimate holds at every layer and for every query, including those
whose own child weight is zero. -/
theorem avg_childWeight_le_half_mass (j : ℕ) (t : E) {s : ℝ} (hs : 0 < s)
    {c : ℝ} (hc : 0 ≤ c) (z : Vec n) :
    avg (Fiber.childWeight e M b j t s (offset L (-t)) c) (equalKeys (digits 4) z) ≤
      ENNReal.ofReal (c * RankGap.mass (L : Set E) (s / 2)) := by
  have hw : 0 < Real.sqrt 2 * s := by positivity
  refine le_trans ?_ ((avg_digits_four_eq_bucket b t hw (offset L (-t)) hc z).trans_le ?_)
  · unfold avg
    refine tsum_le_tsum fun y => mul_le_mul_left ?_ _
    rw [Fiber.childWeight_apply]
    split
    · exact le_rfl
    · exact zero_le
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (bucket_doubles_le t hs (b.symm z)) hc)

/-- The normalized root child gives at most `1 / N` to each digit-four
key. The mass comparison absorbs the full factor `R ^ 16` for `R = 2 ^ d`. -/
theorem avg_childWeight_le (t : E) {s N : ℝ} (hs : 0 < s) (hN : 0 < N)
    (hgap : ((2 : ℝ) ^ d) ^ 16 * RankGap.mass (L : Set E) (s / 2) ≤
      RankGap.mass (L : Set E) s) (z : Vec n) :
    avg (Fiber.childWeight e M b 0 t s (offset L (-t))
        (((2 : ℝ) ^ d) ^ 16 / (N * RankGap.mass (L : Set E) s)))
      (equalKeys (digits 4) z) ≤ ENNReal.ofReal (1 / N) := by
  have hW := RankGap.mass_pos (GaussianMass.finite_mass L hs)
  refine (avg_childWeight_le_half_mass e M b 0 t hs (by positivity) z).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hN hW) hN, one_mul, mul_comm _ N]
  exact mul_le_mul_of_nonneg_left hgap hN.le

/-- With no upper blocks the scale factor is one. The required mass
comparison then follows from the inclusion of the doubled lattice in `L`. -/
theorem avg_childWeight_le_zero_blocks (e : L ≃+ ((Fin 0 ⊕ Fin m) → ℤ))
    (M : Maps 0 m) (b : L ≃+ Vec n) (t : E) {s N : ℝ} (hs : 0 < s) (hN : 0 < N) (z : Vec n) :
    avg (Fiber.childWeight (d := 0) e M b 0 t s (offset L (-t))
        (1 / (N * RankGap.mass (L : Set E) s)))
      (equalKeys (digits 4) z) ≤ ENNReal.ofReal (1 / N) := by
  have hgap : ((2 : ℝ) ^ 0) ^ 16 * RankGap.mass (L : Set E) (s / 2) ≤
      RankGap.mass (L : Set E) s := by
    rw [pow_zero, one_pow, one_mul, ← GaussianMass.double_mass]
    exact RankGap.mass_mono (GaussianMass.finite_mass L hs) (GaussianMass.double_quotient L).sub
  simpa only [pow_zero, one_pow] using avg_childWeight_le (d := 0) e M b t hs hN hgap z

end Child

end CVPRelease.Four
