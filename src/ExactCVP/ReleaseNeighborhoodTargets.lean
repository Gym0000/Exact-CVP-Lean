import ExactCVP.ReleaseNeighborhoodPair

/-!
# Distinct target points and their lattice coefficients

The target set is a subset of the ambient space. Its coefficients lie in
one coset of 2L, and both descriptions count each point exactly once.
-/

noncomputable section
namespace CVPRelease.Neighborhood

open CVP CVP.ParityMass CVP.NetMass

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)
    {s : ℝ} {d : ℕ}

/-- Lattice coefficients in the parity class of m that pass the cutoff. -/
def coefficients (m : L) (s : ℝ) (d : ℕ) : Set L :=
  (fun z : L => m + (2 : ℕ) • z) '' moves L s d

theorem mem_coefficients_iff {m a : L} :
    a ∈ coefficients L m s d ↔
      ∃ z : L, Q s (z : E) ≤ 19 * d / 3 ∧ m + (2 : ℕ) • z = a := Iff.rfl

/-- At d = 0 a positive width forces the displacement to vanish. -/
theorem moves_zero (hs : 0 < s) : moves L s 0 = {0} := by
  ext z
  rw [Set.mem_singleton_iff]
  refine ⟨fun hz => ?_, fun h => h.symm ▸ zero_mem_moves L s 0⟩
  by_contra h
  have ne : (z : E) ≠ 0 := fun e => h (Subtype.ext e)
  have hn := norm_pos_iff.mpr ne
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hp : 0 < Q s (z : E) := by unfold Q; positivity
  have le := (mem_moves_iff L).mp hz
  norm_num at le
  exact hp.not_ge le

theorem coefficients_zero (hs : 0 < s) (m : L) : coefficients L m s 0 = {m} := by
  simp [coefficients, moves_zero L hs]

variable [InnerProductSpace ℝ E]

/-- Actual target points, with y itself present via the zero move. -/
def targets (y : E) (s : ℝ) (d : ℕ) : Set E :=
  (fun z : L => y + (2 : ℝ) • (z : E)) '' moves L s d

theorem self_mem_targets (y : E) (s : ℝ) (d : ℕ) : y ∈ targets L y s d :=
  ⟨0, zero_mem_moves L s d, by simp⟩

theorem target_injective (y : E) :
    Function.Injective (fun z : L => y + (2 : ℝ) • (z : E)) := by
  intro z w h
  exact Subtype.ext (smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) (add_left_cancel h))

/-- Intrinsic description via the half-difference from y. -/
theorem mem_targets_iff {p y : E} :
    p ∈ targets L y s d ↔
      (1 / 2 : ℝ) • (p - y) ∈ L ∧ Q s ((1 / 2 : ℝ) • (p - y)) ≤ 19 * d / 3 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul]
    exact ⟨z.property, hz⟩
  · rintro ⟨hL, hq⟩
    refine ⟨⟨_, hL⟩, hq, ?_⟩
    change y + (2 : ℝ) • ((1 / 2 : ℝ) • (p - y)) = p
    rw [smul_smul, one_div, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul,
      add_comm, sub_add_cancel]

/-- Translating these coefficients gives exactly the same-parity target set. -/
theorem targets_eq_translate (x : E) (m : L) (s : ℝ) (d : ℕ) :
    targets L (x + m) s d = (fun a : L => x + (a : E)) '' coefficients L m s d := by
  simp only [targets, coefficients, Set.image_image, AddSubgroup.coe_add,
    two_smul, add_assoc]

theorem target_energy_le_one (x : E) (m : L) {p : E} (hp : p ∈ targets L (x + m) s d) :
    energy (offset L x) s p ≤ 1 := by
  rw [targets_eq_translate] at hp
  obtain ⟨a, _, rfl⟩ := hp
  exact energy_le_one (offset_le L x a) s

/-- Mass on actual points, using the minimum on the whole translate. -/
def targetMass (x : E) (m : L) (s : ℝ) (d : ℕ) : ℝ :=
  ∑' p : targets L (x + m) s d, energy (offset L x) s (p : E)

/-- Reindex by the injective affine map from half-displacements. -/
theorem targetMass_eq_moves (x : E) (m : L) (s : ℝ) (d : ℕ) :
    targetMass L x m s d =
      ∑' z : moves L s d, energy (offset L x) s (x + m + (2 : ℝ) • (z.val : E)) := by
  let e := Equiv.Set.image _ (moves L s d) (target_injective L (x + m))
  exact (e.tsum_eq (fun p => energy (offset L x) s (p.val : E))).symm

/-- Reindex instead by coefficients in the original lattice. -/
theorem targetMass_eq_coefficients (x : E) (m : L) (s : ℝ) (d : ℕ) :
    targetMass L x m s d =
      ∑' a : coefficients L m s d, energy (offset L x) s (x + (a.val : E)) := by
  have inj : Function.Injective (fun a : L => x + (a : E)) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  let e := Equiv.Set.image _ (coefficients L m s d) inj
  rw [targetMass, targets_eq_translate]
  exact (e.tsum_eq (fun p => energy (offset L x) s (p.val : E))).symm

theorem targets_zero (hs : 0 < s) (y : E) : targets L y s 0 = {y} := by
  simp [targets, moves_zero L hs]

theorem targetMass_zero (hs : 0 < s) (x : E) (m : L) :
    targetMass L x m s 0 = energy (offset L x) s (x + m) := by
  rw [targetMass, targets_zero L hs]
  exact tsum_singleton _ (energy (offset L x) s)

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem targets_finite (hs : 0 < s) (y : E) (d : ℕ) : (targets L y s d).Finite :=
  (moves_finite L hs d).image _

theorem coefficients_finite (hs : 0 < s) (m : L) (d : ℕ) :
    (coefficients L m s d).Finite :=
  (moves_finite L hs d).image _

theorem targets_summable (hs : 0 < s) (y : E) (D : ℝ) (d : ℕ) :
    Summable fun p : targets L y s d => energy D s (p : E) := by
  let e := Equiv.Set.image _ (moves L s d) (target_injective L y)
  exact e.summable_iff.mp ((parity_summable L hs D y).subtype _)

/-- The mass can also be taken as a finite sum of distinct ambient points. -/
theorem targetMass_eq_finset (hs : 0 < s) (x : E) (m : L) (d : ℕ) :
    targetMass L x m s d =
      ∑ p ∈ (targets_finite L hs (x + m) d).toFinset, energy (offset L x) s p := by
  have h := Finset.tsum_subtype' (targets_finite L hs (x + m) d).toFinset
    (energy (offset L x) s)
  rw [Set.Finite.coe_toFinset] at h
  exact h

end CVPRelease.Neighborhood
