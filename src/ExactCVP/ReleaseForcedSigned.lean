import ExactCVP.ReleaseForcedLaw

/-! # Independent signed multipliers

The multiplier can have any law on the integers, including mass at zero and
infinite support. Canonical normalization makes the factorization unique for
a nonzero target, even when the service returns erroneous coefficients.
-/

namespace CVPRelease.Forced

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob
open scoped Matrix

variable {n p : ℕ}

/-- Multiply the output coordinates by the same signed integer. -/
def scale (a : ℤ) (x : Coeff n) : Coeff n := fun i => a * x i

theorem scale_eq (a : ℤ) (x : Coeff n) : scale a x = a • x := rfl

/-- The multiplier law is fixed independently of the output. -/
noncomputable def signed (μ : PMF (Coeff n)) (ν : PMF ℤ) : PMF (Coeff n) :=
  μ.bind fun x => ν.map fun a => scale a x

/-- The contribution of one pair of inputs, valid also when either factor is zero. -/
theorem signed_mass (μ : PMF (Coeff n)) (ν : PMF ℤ) (x : Coeff n) (a : ℤ) :
    eventProb μ {x} * eventProb ν {a} ≤ eventProb (signed μ ν) {a • x} := by
  let f := fun u : Coeff n => eventProb (ν.map fun b => scale b u) {a • x}
  have hs := summable_weighted μ (f := f) (fun _ => eventProb_nonneg _ _)
    (fun _ => eventProb_le_one _ _)
  rw [signed, eventProb_bind, eventProb_singleton μ]
  refine le_trans ?_ (hs.le_tsum x fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (eventProb_nonneg _ _))
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  rw [show f x = eventProb ν ((fun b => scale b x) ⁻¹' {a • x}) from eventProb_map _ _ _]
  exact eventProb_mono _ (Set.singleton_subset_iff.mpr rfl)

/-- Even an arbitrary unsuccessful service reply is normalized if its image is nonzero. -/
theorem output_canonical (S : Solver n) (B : RatMatrix n) (z : GFH.Residues n p)
    (x : Coeff n) (hx : x ∈ (output S B z).support) (hx0 : x ≠ 0) :
    IsPrimitive x ∧ IsCanonical x := by
  cases hD : kernelChange z with
  | none =>
    rw [output_none S B hD, PMF.support_pure] at hx
    exact (hx0 hx).elim
  | some D =>
    rw [output_some S B hD, PMF.mem_support_map_iff] at hx
    obtain ⟨c, _, rfl⟩ := hx
    have hc : D *ᵥ c ≠ 0 := by
      intro h
      exact hx0 (by rw [decode, h, coreCoords_zero])
    exact ⟨(coreCoords_spec hc).1, (coreCoords_spec hc).2.1⟩

theorem directionLaw_canonical [NeZero p] (S : Solver n) (B : RatMatrix n)
    (x : Coeff n) (hx : x ∈ (directionLaw S B p).support) (hx0 : x ≠ 0) :
    IsPrimitive x ∧ IsCanonical x := by
  rw [directionLaw, PMF.mem_support_bind_iff] at hx
  obtain ⟨z, _, hz⟩ := hx
  exact output_canonical S B z x hz hx0

/-- For a nonzero signed target there is just one contributing pair. This uses
only the support property of the decoder, with no reliability hypothesis. -/
theorem signed_exact [NeZero p] (S : Solver n) (B : RatMatrix n) (ν : PMF ℤ)
    (y : Direction n) {a : ℤ} (ha : a ≠ 0) :
    eventProb (signed (directionLaw S B p) ν) {a • y.val} =
      eventProb (directionLaw S B p) {y.val} * eventProb ν {a} := by
  have hn : a • y.val ≠ 0 := smul_ne_zero ha (primitive_ne_zero y.property.1)
  rw [signed, eventProb_bind, tsum_eq_single y.val]
  · have he : (fun b => scale b y.val) ⁻¹' {a • y.val} = {a} := by
      ext b
      change b • y.val = a • y.val ↔ b = a
      obtain ⟨i, hi, _⟩ := y.property.2
      exact ⟨fun h => mul_right_cancel₀ hi.ne' (congrFun h i), fun h => h ▸ rfl⟩
    rw [eventProb_map, he, eventProb_singleton (directionLaw S B p)]
  · intro x hxy
    by_cases hx : x ∈ (directionLaw S B p).support
    · have he : (fun b => scale b x) ⁻¹' {a • y.val} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro b hb
        change b • x = a • y.val at hb
        have hbx : b • x ≠ 0 := hb ▸ hn
        have hb0 : b ≠ 0 := fun he => hbx (by rw [he, zero_smul])
        have hx0 : x ≠ 0 := fun he => hbx (by rw [he, smul_zero])
        let u : Direction n := ⟨x, directionLaw_canonical S B x hx hx0⟩
        exact hxy (congrArg Subtype.val (direction_eq_of_zsmul_eq (x := u) (y := y) ha hb0 hb))
      rw [eventProb_map, he, eventProb_empty, mul_zero]
    · rw [((directionLaw S B p).apply_eq_zero_iff _).mpr hx, ENNReal.toReal_zero, zero_mul]

/-- The uniform direction bound after independent signed multiplication. -/
theorem signed_direction [Fact p.Prime] (S : Solver n) (B : RatMatrix n)
    (hS : Reliable S) (hB : B.det ≠ 0) (ν : PMF ℤ) (a : ℤ) (r : ℝ) (y : Direction n)
    (hn : 1 ≤ n) (hr : firstMinimum (Basis.ofRat B hB).points ≤ r)
    (hp : 32768 * Net.need (Basis.ofRat B hB) r ≤ p)
    (hy : y ∈ directionBall (Basis.ofRat B hB) r) :
    1 / (3 * (p : ℝ)) * eventProb ν {a} ≤
      eventProb (signed (directionLaw S B p) ν) {a • y.val} :=
  (mul_le_mul_of_nonneg_right (directionLaw_lower S B hS hB r y hn hr hp hy)
    (eventProb_nonneg ν {a})).trans (signed_mass _ _ _ _)

/-- Apply the rank bound to the actual signed point, at the radius of its primitive
direction. Only this multiplier's mass enters the additional hypothesis. -/
theorem signed_point_rank [Fact p.Prime] (S : Solver n) (B : RatMatrix n)
    (hS : Reliable S) (hB : B.det ≠ 0) (ν : PMF ℤ) (y : Direction n)
    {a : ℤ} (ha : a ≠ 0) (hn : 1 ≤ n)
    (hp : 32768 * Net.need (Basis.ofRat B hB) ‖(Basis.ofRat B hB).point y.val‖ ≤ p)
    (hup : p ≤ 131072 * Net.need (Basis.ofRat B hB) ‖(Basis.ofRat B hB).point y.val‖)
    (hν : 1 / (2 * (a.natAbs : ℝ)) ≤ eventProb ν {a}) :
    1 / (786432 * (Net.withinCount (Basis.ofRat B hB)
      ((Basis.ofRat B hB).point (a • y.val)) : ℝ)) ≤
      eventProb (signed (directionLaw S B p) ν) {a • y.val} := by
  let A := Basis.ofRat B hB
  let r := ‖A.point y.val‖
  have hr : firstMinimum A.points ≤ r := GFH.firstMinimum_le_norm (A.point_mem _)
    ((point_ne_zero_iff A y.val).mpr (primitive_ne_zero y.property.1))
  have hy : y ∈ directionBall A r := (mem_directionBall A r y).mpr le_rfl
  have hx : (a.natAbs : ℝ) * r ≤ ‖A.point (a • y.val)‖ := by
    have he : (a.natAbs : ℝ) = |(a : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [norm_point_zsmul, he]
  have h := Net.point_rank A r y a.natAbs _ hn hr (Int.natAbs_pos.mpr ha) hx hy hp hup
    (fun z => eventProb (output S B z) {y.val}) (fun _ => eventProb_nonneg _ _)
    (forced_probability S B hS hB)
  rw [← directionLaw_prob S B] at h
  rw [signed_exact S B ν y ha]
  exact h.trans (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hν (eventProb_nonneg _ _))

end CVPRelease.Forced
