import ExactCVP.ReleaseLeafTVMass

/-!
# Comparing normalized masses

Take the reference probability times a constant as an intermediate mass.
The absolute errors of both the atoms and the total can be charged relative
to that same constant, with no division by a small lower bound.
-/

noncomputable section

namespace CVPRelease.LeafTV

open GDD.Prob

variable {X : Type*}

/-- Integrate two pointwise inequalities against a normalized discrete law. -/
theorem sum_bounds (μ : PMF X) {m : X → ℝ} (hs : Summable m) {a b : ℝ}
    (h : ∀ x, (μ x).toReal * a ≤ m x ∧ m x ≤ (μ x).toReal * b) :
    a ≤ ∑' x, m x ∧ (∑' x, m x) ≤ b := by
  constructor
  · simpa only [tsum_mul_right, tsum_mass, one_mul] using
      ((summable_mass μ).mul_right a).tsum_le_tsum (fun x => (h x).1) hs
  · simpa only [tsum_mul_right, tsum_mass, one_mul] using
      hs.tsum_le_tsum (fun x => (h x).2) ((summable_mass μ).mul_right b)

/-- A pointwise relative error before normalization gives the same TV budget
after normalization. At each atom we charge the two errors to the two PMFs. -/
theorem Weights.tvDist_le_of_bounds (V : Weights X) (μ : PMF X) {C ε : ℝ}
    (hC : 0 < C)
    (h : ∀ x, (μ x).toReal * (C * (1 - ε)) ≤ V.w x ∧
      V.w x ≤ (μ x).toReal * (C * (1 + ε))) :
    tvDist μ V.pmf ≤ ε := by
  obtain ⟨hl, hu⟩ := sum_bounds μ V.summable h
  have atom (x : X) :
      |(μ x).toReal - (V.pmf x).toReal| ≤ (μ x).toReal * ε + (V.pmf x).toReal * ε := by
    have hnorm : (V.pmf x).toReal * (∑' y, V.w y) = V.w x := by
      rw [V.mass, div_mul_cancel₀ _ V.total_pos.ne']
    have hl' := mul_le_mul_of_nonneg_left hl (ENNReal.toReal_nonneg (a := V.pmf x))
    have hu' := mul_le_mul_of_nonneg_left hu (ENNReal.toReal_nonneg (a := V.pmf x))
    rw [hnorm] at hl' hu'
    apply le_of_mul_le_mul_right _ hC
    rw [← abs_of_pos hC, ← abs_mul, abs_of_pos hC, abs_le]
    constructor
    · linarith only [hl', (h x).2]
    · linarith only [hu', (h x).1]
  have hsum := (summable_tvDist μ V.pmf).tsum_le_tsum atom
    (((summable_mass μ).mul_right ε).add ((summable_mass V.pmf).mul_right ε))
  rw [((summable_mass μ).mul_right ε).tsum_add ((summable_mass V.pmf).mul_right ε),
    tsum_mul_right, tsum_mul_right, tsum_mass, tsum_mass] at hsum
  rw [tvDist_def]
  linarith only [hsum]

variable {P Z : Type*}

/-- A reverse draw specified by its real atom formula. The denominator may
depend on the suffix and on the full reverse history. -/
structure ReverseLaw (P Z : Type*) where
  draw : P → PMF Z
  f : P → Z → ℝ
  G : P → Z → ℝ
  D : ℝ
  ε : ℝ
  D_pos : 0 < D
  ε_nonneg : 0 ≤ ε
  ε_le : ε ≤ 1 / 4
  bounds : ∀ p z, D * (1 - ε) ≤ G p z ∧ G p z ≤ D * (1 + ε)
  mass : ∀ p z, (draw p z).toReal = f p z / G p z

namespace ReverseLaw

variable (R : ReverseLaw P Z)

theorem lower_pos : 0 < R.D * (1 - R.ε) :=
  mul_pos R.D_pos (by linarith only [R.ε_le])

theorem G_pos (p : P) (z : Z) : 0 < R.G p z :=
  R.lower_pos.trans_le (R.bounds p z).1

/-- Recover the unnormalized numerator even at an atom of zero mass. -/
theorem factor (p : P) (z : Z) : R.f p z = (R.draw p z).toReal * R.G p z := by
  rw [R.mass, div_mul_cancel₀ _ (R.G_pos p z).ne']

theorem f_nonneg (p : P) (z : Z) : 0 ≤ R.f p z := by
  rw [R.factor]
  exact mul_nonneg ENNReal.toReal_nonneg (R.G_pos p z).le

theorem atom_bounds (p : P) (z : Z) :
    (R.draw p z).toReal * (R.D * (1 - R.ε)) ≤ R.f p z ∧
    R.f p z ≤ (R.draw p z).toReal * (R.D * (1 + R.ε)) := by
  rw [R.factor]
  exact ⟨mul_le_mul_of_nonneg_left (R.bounds p z).1 ENNReal.toReal_nonneg,
    mul_le_mul_of_nonneg_left (R.bounds p z).2 ENNReal.toReal_nonneg⟩

theorem fiber_summable (p : P) : Summable (R.f p) :=
  Summable.of_nonneg_of_le (R.f_nonneg p) (fun z => (R.atom_bounds p z).2)
    ((summable_mass (R.draw p)).mul_right _)

/-- The true fiber total, with no normalizing assumption on the numerator. -/
def fiberTotal (p : P) : ℝ := ∑' z, R.f p z

theorem fiberTotal_eq (p : P) :
    R.fiberTotal p = ∑' z, (R.draw p z).toReal * R.G p z :=
  tsum_congr (R.factor p)

/-- The same bounds hold for the fiber total because the reverse draw sums to one. -/
theorem fiber_bounds (p : P) :
    R.D * (1 - R.ε) ≤ R.fiberTotal p ∧ R.fiberTotal p ≤ R.D * (1 + R.ε) :=
  sum_bounds (R.draw p) (R.fiber_summable p) (R.atom_bounds p)

theorem fiber_pos (p : P) : 0 < R.fiberTotal p :=
  R.lower_pos.trans_le (R.fiber_bounds p).1

/-- The ideal conditional weights exist for every suffix, including those of weight zero. -/
def fiber (p : P) : Weights Z := ⟨R.f p, R.f_nonneg p, R.fiber_pos p⟩

theorem fiber_mass (p : P) (z : Z) :
    ((R.fiber p).pmf z).toReal = R.f p z / R.fiberTotal p :=
  (R.fiber p).mass z

theorem tvDist_fiber_le (p : P) : tvDist (R.draw p) (R.fiber p).pmf ≤ R.ε :=
  (R.fiber p).tvDist_le_of_bounds _ R.D_pos (R.atom_bounds p)

end ReverseLaw

end CVPRelease.LeafTV
