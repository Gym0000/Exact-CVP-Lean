import ExactCVP.ReleaseFiber
import ExactCVP.ReleaseParity

/-!
# Gaussian marks and leaf rates in integer coordinates

The marks are sampled on the image of a subgroup in the coefficient basis.
Only the rate uses the squared-distance offset and intensity multiplier.
All lattice sums use the ambient subgroup `W.map L.subtype`, with shift `-t`.

* `mark_apply`, `mark_support` and `mark_event` describe the probability law.
* `rate_mul_mark` and `routed_event` recover point and event intensities.
* `sideMass_leaf` supplies the initial weight for the circular tree.
* `leafRate_bound` transfers the full-lattice parity bound to the leaf.
-/

namespace CVPRelease.Normal

open CVP CVP.IntegerAveraging CVP.RankGap CVP.ParityMass
open scoped NNReal ENNReal

variable {n : ℕ} {E : Type*}

section Coordinates

/-- Encode a point of the ambient image of `W` by simply applying `b`.
Membership supplies the proof that the point is in `L`. The domain for
subgroups is definitionally the carrier of `W.map L.subtype`. -/
def coeff {L : Set E} (W : Set L) (b : L ≃ Vec n) : (Subtype.val '' W) ↪ Vec n where
  toFun x := b.toFun ⟨x.val, by
    obtain ⟨y, _, hy⟩ := x.property
    exact hy ▸ y.property⟩
  inj' := by
    intro x y h
    have hi : Function.Injective b.toFun := b.left_inv.injective
    exact Subtype.ext (congrArg (fun z : L => z.val) (hi h))

variable [AddCommGroup E] {L : AddSubgroup E} (W : AddSubgroup L) (b : L ≃+ Vec n)

theorem decode_coeff (x : W.map L.subtype) :
    (b.symm (coeff W b.toEquiv x) : E) = x := by
  exact congrArg L.subtype (b.symm_apply_apply _)

theorem mem_range_coeff (z : Vec n) :
    z ∈ Set.range (coeff W b.toEquiv) ↔ b.symm z ∈ W := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [← AddSubgroup.mem_map_iff_mem L.subtype_injective, AddSubgroup.subtype_apply,
      decode_coeff W b x]
    exact x.property
  · intro hz
    exact ⟨⟨b.symm z, ⟨b.symm z, hz, rfl⟩⟩, b.apply_symm_apply z⟩

open scoped Classical in
/-- Reindex a sum that can depend on both the code and the ambient point.
This works for real series and for extended nonnegative intensities. -/
theorem tsum_restrict {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : Vec n → E → α) :
    (∑' z, if b.symm z ∈ W then f z (b.symm z) else 0) =
      ∑' x : W.map L.subtype, f (coeff W b.toEquiv x) x := by
  refine ((coeff W b.toEquiv).injective.tsum_eq ?_).symm.trans ?_
  · intro z hz
    rw [mem_range_coeff]
    by_contra h
    exact hz (ite_eq_right h)
  · refine tsum_congr fun x => ?_
    rw [ite_eq_left ((mem_range_coeff W b _).mp (Set.mem_range_self x)),
      decode_coeff W b x]

/-- A restricted intensity against any nonnegative test, even an unbounded one. -/
theorem tsum_onLevel_mul (f : E → ℝ≥0∞) (g : Vec n → ℝ≥0∞) :
    (∑' z, Fiber.onLevel W b f z * g z) =
      ∑' x : W.map L.subtype, f x * g (coeff W b.toEquiv x) := by
  simpa only [Fiber.onLevel, ite_mul, zero_mul] using
    tsum_restrict W b (fun z x => f x * g z)

/-- Sum the coefficient weights over the whole ambient subgroup. -/
theorem tsum_onLevel (f : E → ℝ≥0∞) :
    (∑' z, Fiber.onLevel W b f z) = ∑' x : W.map L.subtype, f x := by
  simpa only [mul_one] using tsum_onLevel_mul W b f (fun _ => 1)

/-- The event may be any set of coefficients. Its pullback is taken along
the same injection used to normalize the marks. -/
theorem tsum_onLevel_event (f : E → ℝ≥0∞) (S : Set (Vec n)) :
    (∑' z, S.indicator (Fiber.onLevel W b f) z) =
      ∑' x : (coeff W b.toEquiv ⁻¹' S), f x.val := by
  rw [tsum_subtype (coeff W b.toEquiv ⁻¹' S) (fun x => f x)]
  simpa only [Set.indicator, Set.mem_preimage, mul_ite, mul_one, mul_zero] using!
    tsum_onLevel_mul W b f (S.indicator (fun _ => 1))

end Coordinates

noncomputable section

variable [NormedAddCommGroup E] {L : AddSubgroup E} (W : AddSubgroup L)
  (b : L ≃+ Vec n) (t : E) {w : ℝ}

/-- Subtraction in the mark formula corresponds to the translate by `-t`. -/
theorem tsum_weight_sub (w : ℝ) :
    (∑' x : W.map L.subtype, weight w ((x : E) - t)) =
      shifted (W.map L.subtype) w (-t) := by
  refine tsum_congr fun x => ?_
  rw [sub_eq_add_neg, add_comm]

open scoped Classical in
/-- The ordinary weight series in the coefficient basis. At positive
width its value is strictly positive by `shifted_pos`. -/
theorem tsum_weight_real (w : ℝ) :
    (∑' z, if b.symm z ∈ W then weight w ((b.symm z : E) - t) else 0) =
      shifted (W.map L.subtype) w (-t) :=
  (tsum_restrict W b (fun _ x => weight w (x - t))).trans (tsum_weight_sub W t w)

open scoped Classical in
/-- The numerator for an arbitrary event in the coefficient basis. -/
theorem tsum_weight_real_event (w : ℝ) (S : Set (Vec n)) :
    (∑' z, if b.symm z ∈ W ∧ z ∈ S then weight w ((b.symm z : E) - t) else 0) =
      ∑' x : (coeff W b.toEquiv ⁻¹' S), weight w ((x.val : E) - t) := by
  rw [tsum_subtype (coeff W b.toEquiv ⁻¹' S) (fun x => weight w ((x : E) - t))]
  simpa only [Set.indicator, Set.mem_preimage, ite_and] using!
    tsum_restrict W b (fun z x => if z ∈ S then weight w (x - t) else 0)

/-- A common offset multiplies every term of the shifted sum by the same
strictly positive factor. This identity also applies to the whole lattice. -/
theorem relative_eq (K : AddSubgroup E) (y : E) (D w : ℝ) :
    relative K y D w = Real.exp (Real.pi * D / w^2) * shifted K w y := by
  simp only [relative, shifted, energy_scale, tsum_mul_left]

/-- Per-leaf Poisson rate for the multiplier `c` and common offset `D`. -/
def rate (w D c : ℝ) : ℝ≥0 :=
  (c * relative (W.map L.subtype) (-t) D w).toNNReal

variable {c : ℝ}

theorem coe_rate (w D : ℝ) (hc : 0 ≤ c) :
    (rate W t w D c : ℝ) = c * relative (W.map L.subtype) (-t) D w :=
  Real.coe_toNNReal _ (mul_nonneg hc (tsum_nonneg fun _ => (energy_pos ..).le))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

section Marks

/-- Restrict Gaussian convergence on the original lattice to the subgroup.
In particular `W` need not have finite index. -/
theorem summable_weight (hw : 0 < w) :
    Summable fun x : W.map L.subtype => weight w ((x : E) - t) := by
  let K := W.map L.subtype
  let _ : DiscreteTopology K := DiscreteTopology.of_subset
    (s := (L : Set E)) (t := (K : Set E)) inferInstance (AddSubgroup.map_subtype_le W)
  refine (GaussianMass.summable K hw (-t)).congr fun x => ?_
  rw [sub_eq_add_neg, add_comm]

/-- The zero lattice point alone has strictly positive weight, even if it
is the only point of the subgroup. -/
theorem shifted_pos (hw : 0 < w) : 0 < shifted (W.map L.subtype) w (-t) := by
  rw [← tsum_weight_sub]
  exact (summable_weight W t hw).tsum_pos (fun _ => (weight_pos ..).le) 0 (weight_pos ..)

/-- The total ordinary Gaussian weight in coefficient coordinates. -/
theorem tsum_weight (hw : 0 < w) :
    (∑' z, Fiber.onLevel W b (fun x => ENNReal.ofReal (weight w (x - t))) z) =
      ENNReal.ofReal (shifted (W.map L.subtype) w (-t)) := by
  rw [tsum_onLevel, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (weight_pos ..).le)
    (summable_weight W t hw), tsum_weight_sub]

/-- Ordinary Gaussian weight of an arbitrary event, as a real series over
exactly those points of the ambient subgroup that encode into the event. -/
theorem tsum_weight_event (hw : 0 < w) (S : Set (Vec n)) :
    (∑' z, S.indicator (Fiber.onLevel W b (fun x => ENNReal.ofReal (weight w (x - t)))) z) =
      ENNReal.ofReal (∑' x : (coeff W b.toEquiv ⁻¹' S), weight w ((x.val : E) - t)) := by
  rw [tsum_onLevel_event]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => (weight_pos ..).le)
    ((summable_weight W t hw).subtype _)).symm

/-- The actual mark distribution. It uses only the subgroup, coefficient
basis, target and positive width. The denominator is the shifted mass in
the ambient space, independent of the offset and the intensity. -/
def mark (hw : 0 < w) : PMF (Vec n) :=
  ⟨Fiber.onLevel W b (fun x =>
    ENNReal.ofReal (weight w (x - t) / shifted (W.map L.subtype) w (-t))), by
    have hp := shifted_pos W t hw
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [tsum_onLevel, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => div_nonneg (weight_pos ..).le hp.le) ((summable_weight W t hw).div_const _),
      tsum_div_const, tsum_weight_sub, div_self hp.ne', ENNReal.ofReal_one]⟩

open scoped Classical in
theorem mark_apply (hw : 0 < w) (z : Vec n) :
    mark W b t hw z =
      if b.symm z ∈ W then
        ENNReal.ofReal (weight w ((b.symm z : E) - t) / shifted (W.map L.subtype) w (-t))
      else 0 := rfl

/-- A coefficient has positive probability exactly when it decodes into `W`. -/
theorem mark_pos_iff (hw : 0 < w) (z : Vec n) :
    0 < mark W b t hw z ↔ b.symm z ∈ W := by
  rw [mark_apply]
  split
  · exact iff_of_true (ENNReal.ofReal_pos.mpr (div_pos (weight_pos ..) (shifted_pos W t hw))) ‹_›
  · exact iff_of_false (lt_irrefl _) ‹_›

theorem mark_support (hw : 0 < w) :
    (mark W b t hw).support = b '' (W : Set L) := by
  ext z
  rw [← PMF.apply_pos_iff, mark_pos_iff]
  constructor
  · exact fun h => ⟨b.symm z, h, b.apply_symm_apply z⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [AddEquiv.symm_apply_apply]

/-- Event probabilities are ratios of ordinary Gaussian masses. There is
no finiteness or measurability condition on the event. -/
theorem mark_event (hw : 0 < w) (S : Set (Vec n)) :
    (mark W b t hw).toOuterMeasure S =
      ENNReal.ofReal ((∑' x : (coeff W b.toEquiv ⁻¹' S), weight w ((x.val : E) - t)) /
        shifted (W.map L.subtype) w (-t)) := by
  rw [PMF.toOuterMeasure_apply]
  change (∑' z, S.indicator (Fiber.onLevel W b (fun x =>
    ENNReal.ofReal (weight w (x - t) / shifted (W.map L.subtype) w (-t)))) z) = _
  rw [tsum_onLevel_event, ← tsum_div_const]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun _ => div_nonneg (weight_pos ..).le (shifted_pos W t hw).le)
    (((summable_weight W t hw).subtype _).div_const _)).symm

end Marks

section Intensity

/-- Every real offset gives positive relative mass at a positive width. -/
theorem relative_pos (hw : 0 < w) (D : ℝ) :
    0 < relative (W.map L.subtype) (-t) D w := by
  rw [relative_eq]
  exact mul_pos (Real.exp_pos _) (shifted_pos W t hw)

theorem rate_pos (hw : 0 < w) (D : ℝ) (hc : 0 < c) : 0 < rate W t w D c := by
  rw [← NNReal.coe_pos, coe_rate W t w D hc.le]
  exact mul_pos hc (relative_pos W t hw D)

/-- Multiplying the actual mark probability by its rate restores the
offset energy pointwise, including the zero values outside the subgroup. -/
theorem rate_mul_mark (hw : 0 < w) (D : ℝ) (hc : 0 ≤ c) (z : Vec n) :
    (rate W t w D c : ℝ≥0∞) * mark W b t hw z =
      Fiber.onLevel W b (fun x => ENNReal.ofReal (c * energy D w (x - t))) z := by
  rw [mark_apply, Fiber.onLevel]
  split
  · rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (rate W t w D c).coe_nonneg,
      coe_rate W t w D hc, relative_eq, energy_scale, mul_assoc, mul_assoc,
      mul_div_cancel₀ _ (shifted_pos W t hw).ne']
  · exact mul_zero _

/-- Function equality for substitution into the tree recurrence. -/
theorem rate_smul_mark (hw : 0 < w) (D : ℝ) (hc : 0 ≤ c) :
    rate W t w D c • ⇑(mark W b t hw) =
      Fiber.onLevel W b (fun x => ENNReal.ofReal (c * energy D w (x - t))) :=
  funext (rate_mul_mark W b t hw D hc)

/-- The entire coefficient intensity sums to the rate. -/
theorem tsum_eq_rate (hw : 0 < w) (D : ℝ) (hc : 0 ≤ c) :
    (∑' z, Fiber.onLevel W b (fun x => ENNReal.ofReal (c * energy D w (x - t))) z) =
      (rate W t w D c : ℝ≥0∞) := by
  simp_rw [← rate_mul_mark W b t hw D hc]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- The same sum in terms of the relative mass of the mapped subgroup. -/
theorem tsum_energy (hw : 0 < w) (D : ℝ) (hc : 0 ≤ c) :
    (∑' z, Fiber.onLevel W b (fun x => ENNReal.ofReal (c * energy D w (x - t))) z) =
      ENNReal.ofReal (c * relative (W.map L.subtype) (-t) D w) := by
  rw [tsum_eq_rate W b t hw D hc, ENNReal.coe_nnreal_eq, coe_rate W t w D hc]

/-- The rate times the probability of any event is its total intensity. -/
theorem rate_mul_mark_event (hw : 0 < w) (D : ℝ) (hc : 0 ≤ c) (S : Set (Vec n)) :
    (rate W t w D c : ℝ≥0∞) * (mark W b t hw).toOuterMeasure S =
      ∑' z, S.indicator
        (Fiber.onLevel W b (fun x => ENNReal.ofReal (c * energy D w (x - t)))) z := by
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, rate_mul_mark W b t hw D hc]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]

/-- The same event intensity in ambient coordinates. The sum is over a
subtype of the mapped subgroup, so every admitted point occurs once. -/
theorem tsum_energy_event (hw : 0 < w) (D : ℝ) (hc : 0 ≤ c) (S : Set (Vec n)) :
    (∑' z, S.indicator
        (Fiber.onLevel W b (fun x => ENNReal.ofReal (c * energy D w (x - t)))) z) =
      ENNReal.ofReal (c * ∑' x : (coeff W b.toEquiv ⁻¹' S), energy D w ((x.val : E) - t)) := by
  rw [tsum_onLevel_event, ← tsum_mul_left]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hc (energy_pos ..).le)
    (((summable_energy (summable_weight W t hw) D).subtype _).mul_left c)).symm

/-- Expected number of marks in an arbitrary event on one route through
the ordered Poisson tree. Repeated occurrences contribute separately. -/
theorem routed_event (hw : 0 < w) (D : ℝ) (hc : 0 ≤ c) {m k : ℕ} [NeZero m]
    (path : Fin (k + 1) → PairStream.Digit m) (S : Set (Vec n)) :
    PairMoments.avg (Poisson.routedStream m (rate W t w D c) (mark W b t hw) k)
        (fun xs => PairMoments.total (Parity.leafValues k path xs) (S.indicator (fun _ => 1))) =
      ENNReal.ofReal (c * ∑' x : (coeff W b.toEquiv ⁻¹' S), energy D w ((x.val : E) - t)) := by
  rw [Parity.leaf_intensity, ← tsum_energy_event W b t hw D hc S]
  refine tsum_congr fun z => ?_
  rw [rate_mul_mark W b t hw D hc]
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_one]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]

end Intensity

section Bounds

variable {A N B C : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- An upper comparison of ordinary shifted masses survives the common
change of offset, even when the offset is chosen on the larger lattice. -/
theorem relative_upper (D : ℝ)
    (upper : (W.index : ℝ) * shifted (W.map L.subtype) w (-t) ≤ C * shifted L w (-t)) :
    (W.index : ℝ) * relative (W.map L.subtype) (-t) D w ≤ C * relative L (-t) D w := by
  rw [relative_eq, relative_eq, mul_left_comm (W.index : ℝ), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left upper (Real.exp_pos _).le

/-- Cancel the leaf count and transfer any full-lattice bound. The upper
comparison forces `C` to be nonnegative since the full shifted mass is positive. -/
theorem rate_bound (D : ℝ) (hw : 0 < w) (hA : 0 ≤ A) (hN : 0 < N)
    (upper : (W.index : ℝ) * shifted (W.map L.subtype) w (-t) ≤ C * shifted L w (-t))
    (total : A * relative L (-t) D w ≤ B) :
    N * (rate W t w D (W.index * A / N) : ℝ) ≤ C * B := by
  have hc := div_nonneg (mul_nonneg (Nat.cast_nonneg W.index) hA) hN.le
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((mul_nonneg (Nat.cast_nonneg _) (shifted_pos W t hw).le).trans upper)
    (GaussianMass.shift_pos L hw (-t))
  calc
    _ = A * ((W.index : ℝ) * relative (W.map L.subtype) (-t) D w) := by
      rw [coe_rate W t w D hc, ← mul_assoc, mul_div_cancel₀ _ hN.ne', mul_comm _ A, mul_assoc]
    _ ≤ A * (C * relative L (-t) D w) :=
      mul_le_mul_of_nonneg_left (relative_upper W t D upper) hA
    _ = C * (A * relative L (-t) D w) := mul_left_comm ..
    _ ≤ C * B := mul_le_mul_of_nonneg_left total hC

end Bounds

section Leaves

open CVP.BinaryFiber CVP.CircleKeys

variable {d m : ℕ} (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (J : ℕ) {A N s R C : ℝ} {r a : ℕ → ℝ}

/-- The actual leaf rate uses the index of the circular level and the
squared minimum of the original translate. -/
def leafRate (t : E) (w A N : ℝ) : ℝ≥0 :=
  rate (level e M J) t w (offset L (-t)) ((level e M J).index * A / N)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem leaf_scale_pos (hA : 0 < A) (hN : 0 < N) :
    0 < ((level e M J).index : ℝ) * A / N := by
  rw [index_level]
  positivity

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem coe_leafRate (t : E) (w : ℝ) (hA : 0 < A) (hN : 0 < N) :
    (leafRate e M J t w A N : ℝ) = (level e M J).index * A / N *
      relative ((level e M J).map L.subtype) (-t) (offset L (-t)) w :=
  coe_rate _ t w _ (leaf_scale_pos e M J hA hN).le

theorem leafRate_pos (t : E) (hw : 0 < w) (hA : 0 < A) (hN : 0 < N) :
    0 < leafRate e M J t w A N :=
  rate_pos _ t hw _ (leaf_scale_pos e M J hA hN)

/-- The tree receives the indexed energy on level `J` from the very same
mark distribution for every positive choice of `A` and `N`. -/
theorem leafRate_mul_mark (b : L ≃+ Vec n) (t : E) (hw : 0 < w) (hA : 0 < A)
    (hN : 0 < N) (z : Vec n) :
    (leafRate e M J t w A N : ℝ≥0∞) * mark (level e M J) b t hw z =
      Fiber.onLevel (level e M J) b (fun x => ENNReal.ofReal
        ((level e M J).index * A / N * energy (offset L (-t)) w (x - t))) z :=
  rate_mul_mark _ b t hw _ (leaf_scale_pos e M J hA hN).le z

/-- At depth zero in the remaining subtree the reference measure is exactly
the child weight used in the ordered-pair transfer at layer `j`. -/
theorem sideMass_leaf (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (g j : ℕ) (t : E) (hs : 0 < s) (hA : 0 < A) (hN : 0 < N) :
    TreeInduction.sideMass g (leafRate e M (j+1) t (Real.sqrt 2 * s) A N)
        (mark (level e M (j+1)) b t (show 0 < Real.sqrt 2 * s by positivity))
        (TreeInduction.below (CircleTree.rules e M b order) j) 0 =
      Fiber.childWeight e M b j t s (offset L (-t)) ((level e M (j+1)).index * A / N) :=
  funext (leafRate_mul_mark e M (j+1) b t (show 0 < Real.sqrt 2 * s by positivity) hA hN)

/-- The leaf bound at the last positive level of a parity prefix.
Only the upper half of the shifted comparison at this target is needed. -/
theorem leafRate_bound (t : E) (hs : 0 < s) (hR : 0 < R)
    (growth : R ^ 16 ≤ mass (L : Set E) s / mass (L : Set E) (s / 2))
    (levels : Parity.Levels L s R r a J) (hJ : 1 ≤ J) (hA : 0 < a J) (hN : 0 < N)
    (upper : ((level e M J).index : ℝ) * shifted ((level e M J).map L.subtype) (r J) (-t) ≤
      C * shifted L (r J) (-t)) :
    N * (leafRate e M J t (r J) (a J) N : ℝ) ≤ C * (2 : ℝ) ^ Discrete.rank L / R := by
  rw [mul_div_assoc]
  exact rate_bound (level e M J) t _ (levels.width_pos hs hJ le_rfl) hA.le hN upper
    (Parity.level_total (-t) hs hR growth levels hJ le_rfl)

/-- The circular shear estimate supplies the comparison at the leaf.
The width recurrence already ensures the required lower bound on `r J`. -/
theorem leafRate_bound_of_good (t : E) (hs : 0 < s) (hR : 0 < R)
    (growth : R ^ 16 ≤ mass (L : Set E) s / mass (L : Set E) (s / 2))
    (levels : Parity.Levels L s R r a J) (hJ : 1 ≤ J) (hA : 0 < a J) (hN : 0 < N)
    (good : M ∉ BinaryShear.bad L e s (ParityLift.defect d)) :
    N * (leafRate e M J t (r J) (a J) N : ℝ) ≤
      (1 + ParityLift.defect d) ^ ((J + 2) / 3) * (2 : ℝ) ^ Discrete.rank L / R := by
  have width : (2 : ℝ) ^ ((J - 1) / 3) * s ≤ r J := by
    rw [levels.width_eq hJ le_rfl]
    apply mul_le_mul_of_nonneg_right _ hs.le
    calc
      _ = Real.sqrt 2 ^ (2 * ((J - 1) / 3)) := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
      _ ≤ Real.sqrt 2 ^ J := pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num)) (by omega)
  exact leafRate_bound e M J t hs hR growth levels hJ hA hN
    (CircleKeys.simultaneous L e M hs good J width (-t)).2

/-- With no doubled columns the comparison is exact at every depth.
There is no shear condition or approximation loss. -/
theorem leafRate_bound_aux (e₀ : L ≃+ ((Fin (15*0) ⊕ Fin m) → ℤ)) (M₀ : Maps (15*0) m)
    (J : ℕ) (t : E) (hs : 0 < s) (hR : 0 < R)
    (growth : R ^ 16 ≤ mass (L : Set E) s / mass (L : Set E) (s / 2))
    (levels : Parity.Levels L s R r a J) (hJ : 1 ≤ J) (hA : 0 < a J) (hN : 0 < N) :
    N * (leafRate e₀ M₀ J t (r J) (a J) N : ℝ) ≤ (2 : ℝ) ^ Discrete.rank L / R := by
  have upper := (CircleKeys.exact_aux L e₀ M₀ J (r J) (-t)).le
  simpa only [one_mul] using leafRate_bound e₀ M₀ J t hs hR growth levels hJ hA hN
    (C := 1) (by rw [one_mul]; exact upper)

end Leaves

end

end CVPRelease.Normal
