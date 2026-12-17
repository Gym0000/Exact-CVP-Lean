module

public import GDD.External.GFH.Packing
public import CvprVendor.GDD26.PreprocessingLemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Primitive directions of a Euclidean lattice -/

public section

namespace GDD.External.SD16

open GDD.Lattice
open CvprFasterSVP.GDD26 (primitiveCoeffs gcd_smul_primitiveCoeffs gcd_primitiveCoeffs_eq_one)

variable {n : ℕ}

/-- Integer coordinates of points of a column lattice. -/
abbrev Coeff (n : ℕ) := Fin n → ℤ

/-- The first nonzero coordinate in the input ordering. -/
@[expose] def firstNonzero {α : Type*} [Zero α] [DecidableEq α] (z : Fin n → α) : Option (Fin n) :=
  if h : (Finset.univ.filter fun i => z i ≠ 0).Nonempty then
    some ((Finset.univ.filter fun i => z i ≠ 0).min' h)
  else none

lemma firstNonzero_eq_none_iff {α : Type*} [Zero α] [DecidableEq α] {z : Fin n → α} :
    firstNonzero z = none ↔ z = 0 := by
  unfold firstNonzero
  split_ifs with h
  · simp only [false_iff]
    obtain ⟨i, hi⟩ := h
    intro hz
    simp [hz] at hi
  · simp only [true_iff]
    funext i
    by_contra hi
    exact h ⟨i, by simpa using hi⟩

lemma firstNonzero_eq_some_iff {α : Type*} [Zero α] [DecidableEq α]
    {z : Fin n → α} {j : Fin n} :
    firstNonzero z = some j ↔ z j ≠ 0 ∧ ∀ i < j, z i = 0 := by
  let S := Finset.univ.filter fun i => z i ≠ 0
  change (if h : S.Nonempty then some (S.min' h) else none) = some j ↔ _
  have hmem (i : Fin n) : i ∈ S ↔ z i ≠ 0 := by simp [S]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨(hmem _).mp (S.min'_mem h), fun i hi => ?_⟩
      by_contra hz
      exact (not_le_of_gt hi) (S.min'_le _ ((hmem _).mpr hz))
    · rintro ⟨hj, hmin⟩
      apply le_antisymm (S.min'_le j ((hmem _).mpr hj))
      apply le_of_not_gt
      intro hlt
      exact (hmem _).mp (S.min'_mem h) (hmin _ hlt)
  · exact ⟨by simp, fun hj => (h ⟨j, (hmem _).mpr hj.1⟩).elim⟩

/-- A primitive coordinate vector has gcd one, with the gcd normalized to be nonnegative. -/
@[expose] def IsPrimitive (z : Coeff n) : Prop := Finset.univ.gcd z = 1

/-- The sign convention for primitive directions: the first nonzero coordinate is positive. -/
@[expose] def IsCanonical (z : Coeff n) : Prop := ∃ j, 0 < z j ∧ ∀ i < j, z i = 0

/-- Primitive directions modulo sign, represented by their canonical integer coordinates. -/
abbrev Direction (n : ℕ) := {z : Coeff n // IsPrimitive z ∧ IsCanonical z}

lemma primitive_ne_zero {z : Coeff n} (hz : IsPrimitive z) : z ≠ 0 := by
  rintro rfl
  have h : Finset.univ.gcd (0 : Coeff n) = 0 := Finset.gcd_eq_zero_iff.mpr (by simp)
  simp [IsPrimitive, h] at hz

lemma gcd_zsmul (a : ℤ) (z : Coeff n) :
    Finset.univ.gcd (a • z) = |a| * Finset.univ.gcd z := by
  simp only [Pi.smul_def, zsmul_eq_mul]
  rw [Finset.gcd_mul_left, ← Int.abs_eq_normalize]
  rfl

lemma point_add (B : Basis n) (x y : Coeff n) : B.point (x + y) = B.point x + B.point y := by
  simp only [Basis.point_eq_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma point_zsmul (B : Basis n) (a : ℤ) (x : Coeff n) : B.point (a • x) = a • B.point x := by
  simp only [Basis.point_eq_sum, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rfl

lemma point_sub (B : Basis n) (x y : Coeff n) : B.point (x - y) = B.point x - B.point y := by
  simp only [Basis.point_eq_sum, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

@[simp] lemma point_ne_zero_iff (B : Basis n) (x : Coeff n) : B.point x ≠ 0 ↔ x ≠ 0 := by
  rw [← B.point_zero, B.point_injective.ne_iff]

lemma norm_point_zsmul (B : Basis n) (a : ℤ) (x : Coeff n) :
    ‖B.point (a • x)‖ = |(a : ℝ)| * ‖B.point x‖ := by
  rw [point_zsmul, ← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]

/-- Coordinate gcd one is equivalent to the intrinsic primitive-vector property. -/
theorem isPrimitive_iff (B : Basis n) (z : Coeff n) : IsPrimitive z ↔
    B.point z ≠ 0 ∧ ∀ (k : ℤ), 2 ≤ k → ∀ x ∈ B.points, B.point z ≠ k • x := by
  constructor
  · intro hz
    refine ⟨(point_ne_zero_iff B z).mpr (primitive_ne_zero hz), fun k hk x hx heq => ?_⟩
    obtain ⟨u, rfl⟩ := B.mem_points_iff.mp hx
    have hzu := B.point_injective (heq.trans (point_zsmul B k u).symm)
    have hd : k ∣ (1 : ℤ) := by
      change Finset.univ.gcd z = 1 at hz
      rw [← hz, hzu]
      exact Finset.dvd_gcd fun i _ => ⟨u i, by simp⟩
    have := Int.natAbs_dvd_natAbs.mpr hd
    simp at this
    omega
  · rintro ⟨hz, h⟩
    let g := Finset.univ.gcd z
    have hgz : g ≠ 0 := by
      intro hg
      exact (point_ne_zero_iff B z).mp hz
        (funext fun i => Finset.gcd_eq_zero_iff.mp hg i (Finset.mem_univ i))
    have hg : 0 ≤ g := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
    by_contra hn
    change g ≠ 1 at hn
    exact h g (by omega) _ (B.point_mem (primitiveCoeffs z))
      ((congrArg B.point (gcd_smul_primitiveCoeffs z)).trans (point_zsmul B _ _))

/-- Normalize nonzero integer coordinates by their gcd and then by their first nonzero sign. -/
@[expose] def coreCoords (z : Coeff n) : Coeff n :=
  let u := primitiveCoeffs z
  match firstNonzero u with
  | none => u
  | some j => if u j < 0 then -u else u

lemma coreCoords_spec {z : Coeff n} (hz : z ≠ 0) :
    IsPrimitive (coreCoords z) ∧ IsCanonical (coreCoords z) ∧
      ∃ a : ℤ, a ≠ 0 ∧ z = a • coreCoords z := by
  let u := primitiveCoeffs z
  have hu : IsPrimitive u := gcd_primitiveCoeffs_eq_one z hz
  have he : z = Finset.univ.gcd z • u := gcd_smul_primitiveCoeffs z
  have hg : Finset.univ.gcd z ≠ 0 := by
    intro h
    exact hz (by simpa [h] using he)
  unfold coreCoords
  let c : Coeff n := match firstNonzero u with | none => u | some j => if u j < 0 then -u else u
  change IsPrimitive c ∧ IsCanonical c ∧ ∃ a : ℤ, a ≠ 0 ∧ z = a • c
  cases hj : firstNonzero u with
  | none => exact (primitive_ne_zero hu (firstNonzero_eq_none_iff.mp hj)).elim
  | some j =>
    have ⟨hj₀, hmin⟩ := firstNonzero_eq_some_iff.mp hj
    simp only [c, hj]
    split_ifs with hneg
    · refine ⟨?_, ⟨j, by simpa using hneg, fun i hi => by simp [hmin i hi]⟩,
        -Finset.univ.gcd z, neg_ne_zero.mpr hg, ?_⟩
      · change Finset.univ.gcd (-u) = 1
        rw [← neg_one_zsmul u, gcd_zsmul]
        simp [show Finset.univ.gcd u = 1 from hu]
      · simpa using he
    · exact ⟨hu, ⟨j, by omega, hmin⟩, _, hg, he⟩

/-- The canonical primitive direction of a nonzero coordinate vector. -/
@[expose] def core (z : Coeff n) (hz : z ≠ 0) : Direction n :=
  ⟨coreCoords z, (coreCoords_spec hz).1, (coreCoords_spec hz).2.1⟩

/-- The primitive core of a nonzero point, with coordinates in the original input basis. -/
noncomputable def primitiveCore (B : Basis n) (w : E n) (hw : w ∈ B.points) (h0 : w ≠ 0) :
    Direction n :=
  core (B.coords.symm ⟨w, hw⟩) (by
    intro he
    have h := congrArg (fun z => B.point z) he
    rw [← Basis.coe_coords, Equiv.apply_symm_apply, Basis.point_zero] at h
    exact h0 h)

/-- A nonzero point is a nonzero integer multiple of its primitive core. -/
lemma primitiveCore_factor (B : Basis n) {w : E n} (hw : w ∈ B.points) (h0 : w ≠ 0) :
    ∃ a : ℤ, a ≠ 0 ∧ w = a • B.point (primitiveCore B w hw h0).val := by
  let z := B.coords.symm ⟨w, hw⟩
  have hwz : B.point z = w := by
    rw [← Basis.coe_coords]
    simp [z]
  have hz : z ≠ 0 := (point_ne_zero_iff B z).mp (hwz ▸ h0)
  obtain ⟨a, ha, he⟩ := (coreCoords_spec hz).2.2
  unfold primitiveCore
  change ∃ a : ℤ, a ≠ 0 ∧ w = a • B.point (coreCoords z)
  exact ⟨a, ha, hwz.symm.trans ((congrArg B.point he).trans (point_zsmul B _ _))⟩

lemma abs_cast_int_ge_one {a : ℤ} (ha : a ≠ 0) : 1 ≤ |(a : ℝ)| := by
  have h : (1 : ℤ) ≤ |a| := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos h]
      omega
  exact_mod_cast h

/-- Passing to the primitive core weakly decreases the norm. -/
lemma norm_primitiveCore_le (B : Basis n) {w : E n} (hw : w ∈ B.points) (h0 : w ≠ 0) :
    ‖B.point (primitiveCore B w hw h0).val‖ ≤ ‖w‖ := by
  obtain ⟨a, ha, he⟩ := primitiveCore_factor B hw h0
  calc
    _ ≤ |(a : ℝ)| * ‖B.point (primitiveCore B w hw h0).val‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (abs_cast_int_ge_one ha)
    _ = ‖w‖ := by rw [← norm_point_zsmul, point_zsmul]; exact congrArg norm he.symm

lemma direction_eq_of_zsmul_eq {x y : Direction n} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hxy : b • x.val = a • y.val) : x = y := by
  have hab := congrArg (Finset.univ.gcd : Coeff n → ℤ) hxy
  rw [gcd_zsmul, gcd_zsmul, show Finset.univ.gcd x.val = 1 from x.property.1,
    show Finset.univ.gcd y.val = 1 from y.property.1, mul_one, mul_one] at hab
  obtain hba | hba := abs_eq_abs.mp hab
  · apply Subtype.ext
    change x.val = y.val
    rw [← hba] at hxy
    funext i
    exact mul_left_cancel₀ hb (congrFun hxy i)
  · exfalso
    have hn : x.val = -y.val := by
      funext i
      have h : b * x.val i = a * y.val i := congrFun hxy i
      rw [hba] at h
      apply mul_left_cancel₀ ha
      simp only [Pi.neg_apply, mul_neg]
      linarith only [h]
    obtain ⟨i, hi, him⟩ := x.property.2
    obtain ⟨j, hj, hjm⟩ := y.property.2
    have hcoord (k : Fin n) : x.val k = -y.val k := congrFun hn k
    rcases lt_trichotomy i j with hij | rfl | hji
    · linarith [hcoord i, hjm i hij]
    · linarith [hcoord i]
    · linarith [hcoord j, him j hji]

lemma primitiveCore_eq_of_point_eq_zsmul (B : Basis n) {w : E n}
    (hw : w ∈ B.points) (h0 : w ≠ 0) (y : Direction n)
    {a : ℤ} (ha : a ≠ 0) (he : w = a • B.point y.val) :
    primitiveCore B w hw h0 = y := by
  obtain ⟨b, hb, hb'⟩ := primitiveCore_factor B hw h0
  apply direction_eq_of_zsmul_eq ha hb
  apply B.point_injective
  rw [point_zsmul, point_zsmul, ← hb', ← he]

lemma realBasis_coordinates (B : Basis n) (z : Coeff n) :
    B.realBasis.equivFun (B.point z) = fun i => (z i : ℝ) := by
  apply B.realBasis.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply, Basis.point_eq_sum]
  simp only [Int.cast_smul_eq_zsmul]

/-- Distinct canonical directions give linearly independent real vectors. -/
theorem direction_pair_independent (B : Basis n) {x y : Direction n} (hxy : x ≠ y) :
    LinearIndependent ℝ ![B.point x.val, B.point y.val] := by
  have hx := (point_ne_zero_iff B _).mpr (primitive_ne_zero x.property.1)
  have hy := (point_ne_zero_iff B _).mpr (primitive_ne_zero y.property.1)
  apply (LinearIndependent.pair_iff' hx).mpr
  intro c hc
  have hc0 : c ≠ 0 := fun h => hy ((h ▸ hc).symm.trans (zero_smul ℝ _))
  have he (i : Fin n) : c * (x.val i : ℝ) = (y.val i : ℝ) := by
    have h := congrArg (fun w => B.realBasis.equivFun w i) hc
    simpa only [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, realBasis_coordinates] using h
  obtain ⟨j, hj, _⟩ := x.property.2
  have hyj : y.val j ≠ 0 := by
    intro hz
    have hxj : (x.val j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    exact (mul_ne_zero hc0 hxj) ((he j).trans (by simp [hz]))
  apply hxy (direction_eq_of_zsmul_eq hj.ne' hyj ?_)
  funext i
  change y.val j * x.val i = x.val j * y.val i
  exact_mod_cast (show (y.val j : ℝ) * x.val i = (x.val j : ℝ) * y.val i by
    rw [← he j, ← he i]
    ring)

/-- Closed ball of canonical primitive directions. -/
@[expose] def shortDirections (B : Basis n) (r : ℝ) : Set (Direction n) :=
  {y | ‖B.point y.val‖ ≤ r}

lemma shortDirections_finite (B : Basis n) (r : ℝ) : (shortDirections B r).Finite := by
  let f : Direction n → E n := fun y => B.point y.val
  have hf : Function.Injective f := B.point_injective.comp Subtype.val_injective
  apply Set.Finite.of_finite_image _ hf.injOn
  exact (GFH.lattice_closedBall_finite B.points r).subset
    (Set.image_subset_iff.mpr fun y hy => by
      change ‖B.point y.val‖ ≤ r at hy
      exact ⟨Metric.mem_closedBall.mpr (by simpa [f, dist_zero_right] using hy), B.point_mem y.val⟩)

/-- Finite closed ball of canonical primitive directions, used for probability sums. -/
noncomputable def directionBall (B : Basis n) (r : ℝ) : Finset (Direction n) :=
  (shortDirections_finite B r).toFinset

@[simp] lemma mem_directionBall (B : Basis n) (r : ℝ) (y : Direction n) :
    y ∈ directionBall B r ↔ ‖B.point y.val‖ ≤ r := by
  rw [directionBall, Set.Finite.mem_toFinset]
  rfl

/-- `C_L(r)`, counting each pair of opposite primitive vectors once. -/
@[expose] noncomputable def directionCount (B : Basis n) (r : ℝ) : ℕ := (directionBall B r).card

lemma directionCount_pos (B : Basis n) (hn : 1 ≤ n) {r : ℝ} (hr : firstMinimum B.points ≤ r) :
    0 < directionCount B r := by
  obtain ⟨w, hw, h0, hmin⟩ :=
    GFH.firstMinimum_attained B.points (GFH.basis_has_nonzero_point B hn)
  refine Finset.card_pos.mpr ⟨primitiveCore B w hw h0, (mem_directionBall B r _).mpr ?_⟩
  exact (norm_primitiveCore_le B hw h0).trans (hmin.le.trans hr)

lemma directionCount_eq_zero_of_lt_firstMinimum (B : Basis n) {r : ℝ}
    (hr : r < firstMinimum B.points) : directionCount B r = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hr.not_ge ((GFH.firstMinimum_le_norm (B.point_mem y.val)
    ((point_ne_zero_iff B _).mpr (primitive_ne_zero y.property.1))).trans
      ((mem_directionBall B r y).mp hy))

end GDD.External.SD16
