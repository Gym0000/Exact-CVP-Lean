import CVP.ParityMassDiscrete
import CVP.LayerLoad
import CVP.GaussianGrowth
import ExactCVP.ReleaseParityRoute

/-!
# Parity caps for the Gaussian tree

A common squared-distance offset is used throughout the translate. At each
step the half-difference in the square identity shifts the class index from
`i` to `i - f`. A uniform bound therefore propagates without selecting a
largest class. Only the final sum over classes needs representatives.

`level_cap` and `level_total` apply to any finite prefix satisfying the
two recurrences. `routed_leaf_caps` constructs positive coefficients and
realizes these bounds as first moments of the ordered Poisson input.
-/

namespace CVPRelease.Parity

open CVP CVP.RankGap CVP.ParityMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (L : AddSubgroup E) [DiscreteTopology L] (x : E)
  {s w R D A B C : ℝ}

/-- A common bound at width `w` controls every squared bucket at width `√2 w`.
The centered Gaussian supplies the summable majorant on the half-differences. -/
theorem scaled_square_le (hw : 0 < w) (hA : 0 ≤ A)
    (cap : ∀ i : L, A * bucket L (x + (i : E)) D w ≤ C) (i : L) :
    A * bucket L (x + (i : E)) D (Real.sqrt 2 * w) ^ 2 ≤ mass (L : Set E) w * C := by
  have weights : Summable fun f : L => weight w (f : E) := GaussianMass.finite_mass L hw
  have major (f : L) :
      A * (weight w (f : E) * bucket L (x + (i : E) - f) D w) ≤ weight w (f : E) * C := by
    rw [mul_left_comm, add_sub_assoc, ← AddSubgroup.coe_sub]
    exact mul_le_mul_of_nonneg_left (cap (i - f)) (weight_pos ..).le
  have sm := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg hA (mul_nonneg (weight_pos ..).le
      (tsum_nonneg fun _ => (energy_pos ..).le))) major (weights.mul_right C)
  rw [Discrete.square L hw, ← tsum_mul_left]
  exact (sm.tsum_le_tsum major (weights.mul_right C)).trans_eq (tsum_mul_right ..)

/-- Interpolation at the centered widths `s`, `s / √2` and `s / 2` gives a
fourth-power estimate at every translate of the wide parity class. -/
theorem bucket_fourth_le (hs : 0 < s) (i : L) :
    bucket L (x + (i : E)) (offset L x) (Real.sqrt 2 * s) ^ 4 ≤
      mass (L : Set E) s ^ 3 * mass (L : Set E) (s / 2) := by
  have narrow (j : L) :
      1 * bucket L (x + (j : E)) (offset L x) s ≤ mass (L : Set E) (s / Real.sqrt 2) := by
    have h := Discrete.class_upper L (by positivity : 0 < s / Real.sqrt 2)
      (x + (j : E)) (offset L x) (fun k => by
        rw [add_assoc, ← AddSubgroup.coe_add]
        exact offset_le L x (j + k))
    rw [mul_div_cancel₀ s (by positivity : Real.sqrt 2 ≠ 0)] at h
    exact (one_mul _).trans_le h
  have hsq := scaled_square_le L x hs zero_le_one narrow i
  rw [one_mul] at hsq
  calc
    _ = (bucket L (x + (i : E)) (offset L x) (Real.sqrt 2 * s) ^ 2) ^ 2 := by
      rw [← pow_mul]
    _ ≤ (mass (L : Set E) s * mass (L : Set E) (s / Real.sqrt 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = mass (L : Set E) s ^ 2 * mass (L : Set E) (s / Real.sqrt 2) ^ 2 := mul_pow ..
    _ ≤ mass (L : Set E) s ^ 2 * (mass (L : Set E) s * mass (L : Set E) (s / 2)) :=
      mul_le_mul_of_nonneg_left (Discrete.centered_interpolation L hs).2 (sq_nonneg _)
    _ = _ := by ring

/-- The level-one coefficient gives a load of at most `1 / R` in every
parity class, including classes represented by arbitrary lattice points. -/
theorem base_cap (hs : 0 < s) (hR : 0 < R)
    (growth : R ^ 16 ≤ mass (L : Set E) s / mass (L : Set E) (s / 2)) (i : L) :
    R ^ 3 / mass (L : Set E) s *
      bucket L (x + (i : E)) (offset L x) (Real.sqrt 2 * s) ≤ 1 / R := by
  have hW := mass_pos (GaussianMass.finite_mass L hs)
  have half := mass_pos (GaussianMass.finite_mass L (half_pos hs))
  have hratio := (le_div_iff₀ half).mp growth
  rw [le_div_iff₀ hR, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hW, one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hW.le
  calc
    _ = R ^ 16 * bucket L (x + (i : E)) (offset L x) (Real.sqrt 2 * s) ^ 4 := by ring
    _ ≤ R ^ 16 * (mass (L : Set E) s ^ 3 * mass (L : Set E) (s / 2)) :=
      mul_le_mul_of_nonneg_left (bucket_fourth_le L x hs i) (pow_nonneg hR.le _)
    _ = mass (L : Set E) s ^ 3 * (R ^ 16 * mass (L : Set E) (s / 2)) := by ring
    _ ≤ mass (L : Set E) s ^ 3 * mass (L : Set E) s :=
      mul_le_mul_of_nonneg_left hratio (pow_nonneg hW.le _)
    _ = _ := (pow_succ _ _).symm

/-- One step of the tree recurrence. The identity implies `0 ≤ A`, and
squaring the conclusion needs no sign assumption on `B`. The offset can
be any common value at the two levels. -/
theorem step_cap (hw : 0 < w) (hR : 0 < R)
    (adjacent : A = R * mass (L : Set E) w * B ^ 2)
    (cap : ∀ i : L, A * bucket L (x + (i : E)) D w ≤ 1 / R) (i : L) :
    B * bucket L (x + (i : E)) D (Real.sqrt 2 * w) ≤ 1 / R := by
  have hW := mass_pos (GaussianMass.finite_mass L hw)
  have hA : 0 ≤ A := adjacent.symm ▸ mul_nonneg (mul_pos hR hW).le (sq_nonneg B)
  have hsq := scaled_square_le L x hw hA cap i
  rw [le_div_iff₀ hR]
  apply le_of_sq_le_sq _ zero_le_one
  apply (mul_le_mul_iff_right₀ hW).mp
  calc
    _ = A * bucket L (x + (i : E)) D (Real.sqrt 2 * w) ^ 2 * R := by rw [adjacent]; ring
    _ ≤ mass (L : Set E) w * (1 / R) * R := mul_le_mul_of_nonneg_right hsq hR.le
    _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hR.ne', one_pow]

/-- Summing the class caps gives the unrestricted mass, with exactly one
term for each binary tag of the intrinsic integral rank. -/
theorem total_of_cap (hw : 0 < w)
    (cap : ∀ i : L, A * bucket L (x + (i : E)) D w ≤ 1 / R) :
    A * relative L x D w ≤ (2 : ℝ) ^ Discrete.rank L / R := by
  rw [parity_partition (Discrete.representatives L) (Discrete.converges L hw x D),
    Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Discrete.Tag L, 1 / R :=
      Finset.sum_le_sum fun i _ => cap (Discrete.representative L i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Discrete.card_tags, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, mul_one]

/-- The first level and the transitions from positive levels up to `J`.
There is no condition on the values at level zero. -/
structure Levels (s R : ℝ) (r a : ℕ → ℝ) (J : ℕ) : Prop where
  width_one : r 1 = Real.sqrt 2 * s
  coeff_one : a 1 = R ^ 3 / mass (L : Set E) s
  width_next : ∀ j, 1 ≤ j → j < J → r (j + 1) = Real.sqrt 2 * r j
  coeff_next : ∀ j, 1 ≤ j → j < J → a j = R * mass (L : Set E) (r j) * a (j + 1) ^ 2

variable {L} {r a : ℕ → ℝ} {J j : ℕ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- The width equations determine every positive level of the given prefix. -/
theorem Levels.width_eq (levels : Levels L s R r a J) (hj : 1 ≤ j) (hjJ : j ≤ J) :
    r j = Real.sqrt 2 ^ j * s := by
  induction j, hj using Nat.le_induction with
  | base => rw [pow_one, levels.width_one]
  | succ j hj ih =>
    rw [levels.width_next j hj hjJ, ih (Nat.le_of_succ_le hjJ), pow_succ', mul_assoc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem Levels.width_pos (levels : Levels L s R r a J) (hs : 0 < s)
    (hj : 1 ≤ j) (hjJ : j ≤ J) : 0 < r j := by
  rw [levels.width_eq hj hjJ]
  positivity

/-- All classes at all positive levels of an arbitrary tree prefix are
capped. No positivity hypotheses on the supplied sequences are needed. -/
theorem level_cap (hs : 0 < s) (hR : 0 < R)
    (growth : R ^ 16 ≤ mass (L : Set E) s / mass (L : Set E) (s / 2))
    (levels : Levels L s R r a J) (hj : 1 ≤ j) (hjJ : j ≤ J) :
    ∀ i : L, a j * bucket L (x + (i : E)) (offset L x) (r j) ≤ 1 / R := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [levels.width_one, levels.coeff_one]
    exact base_cap L x hs hR growth
  | succ j hj ih =>
    have prev := Nat.le_of_succ_le hjJ
    rw [levels.width_next j hj hjJ]
    exact step_cap L x (levels.width_pos hs hj prev) hR (levels.coeff_next j hj hjJ) (ih prev)

/-- The total unrestricted intensity at any positive level is bounded by
the number of parity classes divided by `R`. -/
theorem level_total (hs : 0 < s) (hR : 0 < R)
    (growth : R ^ 16 ≤ mass (L : Set E) s / mass (L : Set E) (s / 2))
    (levels : Levels L s R r a J) (hj : 1 ≤ j) (hjJ : j ≤ J) :
    a j * relative L x (offset L x) (r j) ≤ (2 : ℝ) ^ Discrete.rank L / R :=
  total_of_cap L x (levels.width_pos hs hj hjJ) (level_cap x hs hR growth levels hj hjJ)

/-- The class load with the label normalization of `CVP.LayerLoad`. -/
theorem level_label_cap {M : ℝ} (hs : 0 < s) (hR : 0 < R) (hM : 0 < M)
    (growth : R ^ 16 ≤ mass (L : Set E) s / mass (L : Set E) (s / 2))
    (levels : Levels L s R r a J) (hj : 1 ≤ j) (hjJ : j ≤ J) (i : L) :
    2 * (R / M) * (a j * bucket L (x + (i : E)) (offset L x) (r j)) ≤ 2 / M := by
  let load (n : ℕ) := a n * bucket L (x + (i : E)) (offset L x) (r n)
  have cap : load j ≤ R⁻¹ := (level_cap x hs hR growth levels hj hjJ i).trans_eq (one_div R)
  exact Histories.label_mass_bound (p := load) (j := j) hR hM cap le_rfl

/-- At `R = 1` monotonicity of the centered Gaussian discharges the
growth condition, also for the lattice of rank zero. -/
theorem unit_caps (hs : 0 < s) (levels : Levels L s 1 r a J) (hj : 1 ≤ j) (hjJ : j ≤ J) :
    (∀ i : L, a j * bucket L (x + (i : E)) (offset L x) (r j) ≤ 1) ∧
    a j * relative L x (offset L x) (r j) ≤ (2 : ℝ) ^ Discrete.rank L := by
  have growth : (1 : ℝ) ^ 16 ≤ mass (L : Set E) s / mass (L : Set E) (s / 2) := by
    rw [one_pow, one_le_div (mass_pos (GaussianMass.finite_mass L (half_pos hs)))]
    exact GaussianMass.mass_increases L (half_pos hs) (half_le_self hs.le)
  simpa only [div_one] using And.intro (level_cap x hs zero_lt_one growth levels hj hjJ)
    (level_total x hs zero_lt_one growth levels hj hjJ)

variable (L)

/-- The positive square roots give a single coefficient sequence for all
depths. The recursion starts at level one and needs no growth hypothesis. -/
theorem exists_coefficients (hs : 0 < s) (hR : 0 < R) :
    ∃ a : ℕ → ℝ, (∀ j, 1 ≤ j → 0 < a j) ∧
      ∀ J, Levels L s R (fun j => Real.sqrt 2 ^ j * s) a J := by
  let r (j : ℕ) := Real.sqrt 2 ^ j * s
  have hW (j : ℕ) := mass_pos (GaussianMass.finite_mass L (by unfold r; positivity : 0 < r j))
  have hW₀ := mass_pos (GaussianMass.finite_mass L hs)
  let c : ℕ → {v : ℝ // 0 < v} := Nat.rec
    (motive := fun _ => {v : ℝ // 0 < v}) ⟨R ^ 3 / mass (L : Set E) s, by positivity⟩
    (fun n v => ⟨Real.sqrt (v.val / (R * mass (L : Set E) (r (n + 1)))),
      Real.sqrt_pos.2 (div_pos v.property (mul_pos hR (hW _)))⟩)
  refine ⟨fun j => (c (j - 1)).val, fun j _ => (c (j - 1)).property, fun J =>
    ⟨by rw [pow_one], rfl, fun j _ _ => by rw [pow_succ', mul_assoc], ?_⟩⟩
  rintro (_ | n) hj _
  · exact (Nat.not_succ_le_zero _ hj).elim
  · let W := R * mass (L : Set E) (r (n + 1))
    have hW' : 0 < W := mul_pos hR (hW _)
    change (c n).val = W * Real.sqrt ((c n).val / W) ^ 2
    rw [Real.sq_sqrt (div_pos (c n).property hW').le, mul_div_cancel₀ _ hW'.ne']

section Routed

open CVP.PairStream
open scoped NNReal ENNReal

/-- Normalize the unrestricted relative Gaussian into a mark law on `L`.
The per-leaf rate restores exactly the desired intensity at each point. -/
theorem gaussian_leaf_law (D : ℝ) (hw : 0 < w) (hA : 0 ≤ A) :
    ∃ (rate : ℝ≥0) (p : PMF L),
      (rate : ℝ) = A * relative L x D w ∧
      (∀ y : L, p y = ENNReal.ofReal (energy D w (x + (y : E)) / relative L x D w)) ∧
      ∀ y : L, (rate : ℝ≥0∞) * p y = ENNReal.ofReal (A * energy D w (x + (y : E))) := by
  let g (y : L) := energy D w (x + (y : E))
  have sm : Summable g := Discrete.converges L hw x D
  have pos : 0 < ∑' y, g y := sm.tsum_pos (fun _ => (energy_pos ..).le) 0 (energy_pos ..)
  let rate : ℝ≥0 := ⟨A * ∑' y, g y, mul_nonneg hA pos.le⟩
  have norm : ∑' y, ENNReal.ofReal (g y / ∑' z, g z) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => div_nonneg (energy_pos ..).le pos.le)
        (sm.div_const _), tsum_div_const, div_self pos.ne', ENNReal.ofReal_one]
  refine ⟨rate, ⟨_, CompleteLattice.summable.hasSum_iff.mpr norm⟩, rfl, fun _ => rfl, fun y => ?_⟩
  change (rate : ℝ≥0∞) * ENNReal.ofReal (g y / ∑' z, g z) = ENNReal.ofReal (A * g y)
  rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul rate.coe_nonneg]
  change ENNReal.ofReal (A * (∑' z, g z) * (g y / ∑' z, g z)) = _
  rw [mul_assoc, mul_div_cancel₀ _ pos.ne']

variable {L} {m : ℕ} [NeZero m] {k : ℕ}

/-- The expected number of entries on a fixed route whose mark is in
`i + 2L` equals the corresponding bucket load. -/
theorem leaf_class_mean (hw : 0 < w) (hA : 0 ≤ A) (rate : ℝ≥0) (p : PMF L)
    (law : ∀ y : L, (rate : ℝ≥0∞) * p y = ENNReal.ofReal (A * energy D w (x + (y : E))))
    (path : Fin (k + 1) → Digit m) (i : L) :
    let S := Set.range (fun u : L => i + (2 : ℕ) • u)
    PairMoments.avg (Poisson.routedStream m rate p k)
        (fun xs => PairMoments.total (leafValues k path xs) (S.indicator (fun _ => 1))) =
      ENNReal.ofReal (A * bucket L (x + (i : E)) D w) := by
  intro S
  rw [leaf_intensity]
  have support : Function.support
      (fun y => (rate : ℝ≥0∞) * p y * S.indicator (fun _ => 1) y) ⊆ S := by
    intro y hy
    by_contra hn
    exact hy (by simp only [Set.indicator_of_notMem hn, mul_zero])
  have sm := bucket_summable (Discrete.converges L hw x D) i
  rw [← (class_injective L i).tsum_eq support, bucket, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hA (energy_pos ..).le) (sm.mul_left A)]
  refine tsum_congr fun u => ?_
  rw [Set.indicator_of_mem (show i + (2 : ℕ) • u ∈ S from ⟨u, rfl⟩), mul_one, law]
  simp only [AddSubgroup.coe_add, two_smul, add_assoc]

variable (L)

/-- For every depth a single Gaussian law and rate realize the level
intensities on every route of the upstream tree. Both bounds concern
expected counts on the ordered input leaf, before any pairing or capping.
The same positive coefficients work for all depths and branching factors. -/
theorem routed_leaf_caps (hs : 0 < s) (hR : 0 < R)
    (growth : R ^ 16 ≤ mass (L : Set E) s / mass (L : Set E) (s / 2)) :
    ∃ r a : ℕ → ℝ, (∀ J, Levels L s R r a J) ∧ (∀ j, 1 ≤ j → 0 < a j) ∧
      ∀ k : ℕ, ∃ (rate : ℝ≥0) (p : PMF L),
        (rate : ℝ) = a (k + 1) * relative L x (offset L x) (r (k + 1)) ∧
        (∀ y : L, (rate : ℝ≥0∞) * p y =
          ENNReal.ofReal (a (k + 1) * energy (offset L x) (r (k + 1)) (x + (y : E)))) ∧
        ∀ (m : ℕ) [NeZero m] (path : Fin (k + 1) → Digit m),
          let stream := Poisson.routedStream m rate p k
          PairMoments.avg stream (fun xs => ((leafValues k path xs).length : ℝ≥0∞)) ≤
              ENNReal.ofReal ((2 : ℝ) ^ Discrete.rank L / R) ∧
          ∀ i : L,
            let S := Set.range (fun u : L => i + (2 : ℕ) • u)
            PairMoments.avg stream (fun xs =>
              PairMoments.total (leafValues k path xs) (S.indicator (fun _ => 1))) ≤
                ENNReal.ofReal (1 / R) := by
  obtain ⟨a, pos, levels⟩ := exists_coefficients L hs hR
  refine ⟨fun j => Real.sqrt 2 ^ j * s, a, levels, pos, fun k => ?_⟩
  have hk : 1 ≤ k + 1 := Nat.succ_pos k
  have hw := (levels (k + 1)).width_pos hs hk le_rfl
  have ha := (pos (k + 1) hk).le
  have bound := level_total x hs hR growth (levels (k + 1)) hk le_rfl
  have cap := level_cap x hs hR growth (levels (k + 1)) hk le_rfl
  obtain ⟨rate, p, hr, _, law⟩ := gaussian_leaf_law L x (offset L x) hw ha
  refine ⟨rate, p, hr, law, ?_⟩
  intro m _ path stream
  constructor
  · have hrate := hr.trans_le bound
    exact (leaf_mean rate p k path).trans_le ((ENNReal.coe_nnreal_eq rate).trans_le
      (ENNReal.ofReal_le_ofReal hrate))
  · intro i
    exact (leaf_class_mean x hw ha rate p law path i).trans_le (ENNReal.ofReal_le_ofReal (cap i))

end Routed

end CVPRelease.Parity
