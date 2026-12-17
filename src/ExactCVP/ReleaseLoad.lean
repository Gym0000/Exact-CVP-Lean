import ExactCVP.ReleaseFiber
import CVP.ParityMassDiscrete
import CVP.GaussianRatio

/-!
# Reference load of an intermediate circular key

The partners of a supported endpoint `u` run through `u + 2 L_j` exactly
once. The inclusion `2 L_j ≤ L_{j+1}` makes the child-level restriction
automatic throughout this class.

The Gaussian average is a parity bucket at width `w`. The offset contributes
the same positive factor to both sides of a comparison at width `w/2`.
For `j > 0` the step in index is exactly `2^d`, which cancels the
ambient bucket bound in `avg_onLevel_energy_le`.
-/

namespace CVPRelease.Load

open CVP CVP.BinaryFiber CVP.CircleKeys CVP.IntegerAveraging
open CVP.ParityMass CVP.RankGap
open scoped ENNReal

variable {d m n : ℕ} {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- The actual key test, with the queried endpoint first, in ambient coordinates. -/
theorem key_eq_iff_mem_doubles (j : ℕ) (u x : L) :
    (CircleTree.rules e M b order).key j (b u) =
      (CircleTree.rules e M b order).key j (b x) ↔
    (x : E) - (u : E) ∈ GaussianMass.doubles ((level e M j).map L.subtype) := by
  rw [eq_comm, Fiber.key_eq_iff]
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨k, ⟨k, hk, rfl⟩, congrArg L.subtype he⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, he⟩
    exact ⟨k, hk, Subtype.ext he⟩

/-- Each intermediate step doubles one block of `d` columns. The first
step from the root doubles thirteen blocks and is excluded here. -/
theorem index_next_of_pos (j : ℕ) (hj : 0 < j) :
    (level e M (j+1)).index = 2^d * (level e M j).index := by
  rw [index_level, index_level, ← pow_add]
  congr 1
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [blocks]
  ring

/-- Decode a supported coefficient vector into the subgroup used to
restrict its weight. -/
theorem mem_of_onLevel_ne_zero {W : AddSubgroup L} {f : E → ℝ≥0∞} {z : Vec n}
    (hz : Fiber.onLevel W b f z ≠ 0) : b.symm z ∈ W := by
  by_contra h
  exact hz (by simp [Fiber.onLevel, h])

variable [InnerProductSpace ℝ E]

/-- Sum arbitrary extended weights over the complete key class. Doubling is
injective on the lattice and every point of the class survives `onLevel`. -/
theorem avg_onLevel (j : ℕ) (u : L) (hu : u ∈ level e M (j+1)) (f : E → ℝ≥0∞) :
    PairMoments.avg (Fiber.onLevel (level e M (j+1)) b f)
      (PairMoments.equalKeys ((CircleTree.rules e M b order).key j) (b u)) =
    ∑' k : (level e M j).map L.subtype, f ((u : E) + (2 : ℝ) • (k : E)) := by
  let K := (level e M j).map L.subtype
  let i : K →+ L := AddSubgroup.inclusion (AddSubgroup.map_subtype_le (level e M j))
  let g : K → L := fun k => u + (i k + i k)
  have inj : Function.Injective (b ∘ g) := by
    intro k l h
    have h₂ : i k + i k = i l + i l := add_left_cancel (b.injective h)
    exact AddSubgroup.inclusion_injective _ (ParityLift.injective L h₂)
  have image (x : L) :
      (CircleTree.rules e M b order).key j (b u) =
        (CircleTree.rules e M b order).key j (b x) ↔ x ∈ Set.range g := by
    rw [key_eq_iff_mem_doubles]
    constructor
    · rintro ⟨k, hk, he⟩
      have h : x - u = i ⟨k, hk⟩ + i ⟨k, hk⟩ := Subtype.ext he.symm
      exact ⟨⟨k, hk⟩, (sub_eq_iff_eq_add'.mp h).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.property, (add_sub_cancel_left (u : E) ((k : E) + k)).symm⟩
  unfold PairMoments.avg
  refine (inj.tsum_eq ?_).symm.trans ?_
  · intro z hz
    obtain ⟨x, rfl⟩ := b.surjective z
    by_cases h : x ∈ Set.range g
    · obtain ⟨k, rfl⟩ := h
      exact ⟨k, rfl⟩
    · exact (hz (by simp [PairMoments.equalKeys, image, h])).elim
  · refine tsum_congr fun k => ?_
    have hk : i k ∈ level e M j :=
      (AddSubgroup.mem_map_iff_mem L.subtype_injective).mp k.property
    have hg : g k ∈ level e M (j+1) :=
      (level e M (j+1)).add_mem hu (twice_mem_next e M j hk)
    have he := (image (g k)).mpr (Set.mem_range_self k)
    simp only [Function.comp_apply, Fiber.onLevel, AddEquiv.symm_apply_apply, hg,
      PairMoments.equalKeys, he, ↓reduceIte, mul_one, two_smul]
    rfl

/-- The offset factors out before rescaling both the shift and the width. -/
theorem bucket_eq_exp_mul_shifted (K : AddSubgroup E) (x : E) (D w : ℝ) :
    bucket K x D w =
      Real.exp (Real.pi * D / w^2) * shifted K (w/2) ((1/2 : ℝ) • x) := by
  rw [← ParityMass.bucket_eq_shifted, bucket, bucket, ← tsum_mul_left]
  exact tsum_congr fun k => by rw [energy_scale, energy_zero]

/-- Transfer the uniform estimate for shifted Gaussian sums to parity
buckets with a common offset. The comparison constant stays unchanged. -/
theorem index_mul_bucket_le (j : ℕ) (w C : ℝ)
    (hshift : ∀ z : E, ((level e M j).index : ℝ) *
      shifted ((level e M j).map L.subtype) (w/2) z ≤ C * shifted L (w/2) z)
    (x : E) (D : ℝ) :
    ((level e M j).index : ℝ) * bucket ((level e M j).map L.subtype) x D w ≤
      C * bucket L x D w := by
  rw [bucket_eq_exp_mul_shifted, bucket_eq_exp_mul_shifted, mul_left_comm, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hshift _) (Real.exp_pos _).le

/-- The factor `2^d` from passing to the child index is paid for by the
ambient bucket estimate at this particular translate. -/
theorem scaled_bucket_le (j : ℕ) (hj : 0 < j) (x : E) (w D A N C : ℝ)
    (hA : 0 ≤ A) (hN : 0 < N) (hC : 0 ≤ C)
    (hshift : ∀ z : E, ((level e M j).index : ℝ) *
      shifted ((level e M j).map L.subtype) (w/2) z ≤ C * shifted L (w/2) z)
    (hbucket : A * bucket L x D w ≤ 1 / (2 : ℝ)^d) :
    ((level e M (j+1)).index : ℝ) * A / N * bucket ((level e M j).map L.subtype) x D w ≤
      C / N := by
  have hp : 0 < (2 : ℝ)^d := by positivity
  rw [index_next_of_pos e M j hj, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hN.le
  calc
    _ = 2^d * A * (((level e M j).index : ℝ) * bucket ((level e M j).map L.subtype) x D w) := by
      ring
    _ ≤ 2^d * A * (C * bucket L x D w) :=
      mul_le_mul_of_nonneg_left (index_mul_bucket_le e M j w C hshift x D) (mul_nonneg hp.le hA)
    _ = C * (A * bucket L x D w * 2^d) := by ring
    _ ≤ C := mul_le_of_le_one_right hC ((le_div_iff₀ hp).mp hbucket)

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- The Gaussian reference load at a child point is exactly the mass of
its translated parity class in the parent lattice, scaled by `c`. -/
theorem avg_onLevel_energy (j : ℕ) (u : L) (hu : u ∈ level e M (j+1))
    (t : E) (w D c : ℝ) (hw : 0 < w) (hc : 0 ≤ c) :
    PairMoments.avg (Fiber.onLevel (level e M (j+1)) b
      (fun x => ENNReal.ofReal (c * energy D w (x - t))))
      (PairMoments.equalKeys ((CircleTree.rules e M b order).key j) (b u)) =
    ENNReal.ofReal (c * bucket ((level e M j).map L.subtype) (-t + (u : E)) D w) := by
  let K := (level e M j).map L.subtype
  have : DiscreteTopology K :=
    DiscreteTopology.of_subset (s := (L : Set E)) (t := (K : Set E)) inferInstance
      (AddSubgroup.map_subtype_le (level e M j))
  have hs : Summable fun k : K => energy D w (-t + (u : E) + (2 : ℝ) • (k : E)) := by
    simpa only [AddSubgroup.coe_zero, add_zero] using
      bucket_summable (ParityMass.Discrete.converges K hw (-t + (u : E)) D) 0
  rw [avg_onLevel e M b order j u hu, bucket, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hc (energy_pos ..).le) (hs.mul_left c)]
  refine tsum_congr fun k => ?_
  rw [sub_eq_add_neg, add_comm _ (-t), add_assoc]

/-- The same exact load for a supported vector in tree coordinates. -/
theorem avg_onLevel_energy_of_ne_zero (j : ℕ) (z : Vec n)
    (t : E) (w D c : ℝ) (hw : 0 < w) (hc : 0 ≤ c)
    (hz : Fiber.onLevel (level e M (j+1)) b
      (fun x => ENNReal.ofReal (c * energy D w (x - t))) z ≠ 0) :
    PairMoments.avg (Fiber.onLevel (level e M (j+1)) b
      (fun x => ENNReal.ofReal (c * energy D w (x - t))))
      (PairMoments.equalKeys ((CircleTree.rules e M b order).key j) z) =
    ENNReal.ofReal (c * bucket ((level e M j).map L.subtype) (-t + (b.symm z : E)) D w) := by
  simpa only [AddEquiv.apply_symm_apply] using
    avg_onLevel_energy e M b order j (b.symm z) (mem_of_onLevel_ne_zero b hz) t w D c hw hc

/-- Bound the reference load of the implemented key at a child point.
Only the ambient bucket at the queried translate enters the bound. -/
theorem avg_onLevel_energy_le (j : ℕ) (hj : 0 < j) (u : L) (hu : u ∈ level e M (j+1))
    (t : E) (w D c A N C : ℝ) (hw : 0 < w) (hA : 0 ≤ A) (hN : 0 < N) (hC : 0 ≤ C)
    (hc : c = ((level e M (j+1)).index : ℝ) * A / N)
    (hshift : ∀ z : E, ((level e M j).index : ℝ) *
      shifted ((level e M j).map L.subtype) (w/2) z ≤ C * shifted L (w/2) z)
    (hbucket : A * bucket L (-t + (u : E)) D w ≤ 1 / (2 : ℝ)^d) :
    PairMoments.avg (Fiber.onLevel (level e M (j+1)) b
      (fun x => ENNReal.ofReal (c * energy D w (x - t))))
      (PairMoments.equalKeys ((CircleTree.rules e M b order).key j) (b u)) ≤
    ENNReal.ofReal (C / N) := by
  have hc₀ : 0 ≤ c := by rw [hc]; positivity
  rw [avg_onLevel_energy e M b order j u hu t w D c hw hc₀, hc]
  exact ENNReal.ofReal_le_ofReal
    (scaled_bucket_le e M j hj (-t + (u : E)) w D A N C hA hN hC hshift hbucket)

/-- Intermediate partner bound in the supported-input form used by
`OnlinePairing.SupportedCaps`. -/
theorem avg_onLevel_energy_le_of_ne_zero (j : ℕ) (hj : 0 < j) (z : Vec n)
    (t : E) (w D c A N C : ℝ) (hw : 0 < w) (hA : 0 ≤ A) (hN : 0 < N) (hC : 0 ≤ C)
    (hc : c = ((level e M (j+1)).index : ℝ) * A / N)
    (hshift : ∀ y : E, ((level e M j).index : ℝ) *
      shifted ((level e M j).map L.subtype) (w/2) y ≤ C * shifted L (w/2) y)
    (hbucket : A * bucket L (-t + (b.symm z : E)) D w ≤ 1 / (2 : ℝ)^d)
    (hz : Fiber.onLevel (level e M (j+1)) b
      (fun x => ENNReal.ofReal (c * energy D w (x - t))) z ≠ 0) :
    PairMoments.avg (Fiber.onLevel (level e M (j+1)) b
      (fun x => ENNReal.ofReal (c * energy D w (x - t))))
      (PairMoments.equalKeys ((CircleTree.rules e M b order).key j) z) ≤
    ENNReal.ofReal (C / N) := by
  simpa only [AddEquiv.apply_symm_apply] using
    avg_onLevel_energy_le e M b order j hj (b.symm z) (mem_of_onLevel_ne_zero b hz)
      t w D c A N C hw hA hN hC hc hshift hbucket

end CVPRelease.Load
