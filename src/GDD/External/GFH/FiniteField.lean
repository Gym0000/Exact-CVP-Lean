module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fintype.Card

/-! # Directions and hyperplanes over the prime field -/

public section

namespace GDD.External.GFH

variable {n p : ℕ}

/-- The coordinate space of the quotient `p⁻¹L/L`. -/
abbrev Residues (n p : ℕ) := Fin n → ZMod p

/-- Sampling a nonzero vector gives a direction, with the same number of
representatives for each direction. -/
abbrev NonzeroVector (n p : ℕ) := {v : Residues n p // v ≠ 0}

/-- Integer coordinate reduction modulo `p`. -/
def reduce (n p : ℕ) : (Fin n → ℤ) →ₗ[ℤ] Residues n p where
  toFun z i := z i
  map_add' x y := funext fun i ↦ Int.cast_add (x i) (y i)
  map_smul' a x := funext fun i ↦ by simp [zsmul_eq_mul]

@[simp] lemma reduce_apply (z : Fin n → ℤ) (i : Fin n) :
    reduce n p z i = (z i : ZMod p) := by
  unfold reduce
  rfl

/-- The lift with coordinates in `[0,p)`. -/
def lift (v : Residues n p) : Fin n → ℤ := fun i ↦ (v i).val

@[simp] lemma reduce_lift [NeZero p] (v : Residues n p) :
    reduce n p (lift v) = v := by
  funext i
  rw [reduce_apply, lift, Int.cast_natCast, ZMod.natCast_zmod_val]

lemma reduce_surjective : Function.Surjective (reduce n p) := by
  intro v
  choose z hz using fun i ↦ ZMod.intCast_surjective (v i)
  exact ⟨z, funext hz⟩

lemma reduce_eq_zero_iff (z : Fin n → ℤ) :
    reduce n p z = 0 ↔ ∃ w : Fin n → ℤ, z = (p : ℤ) • w := by
  constructor
  · intro hz
    have h i : (p : ℤ) ∣ z i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hz i)
    choose w hw using h
    exact ⟨w, funext hw⟩
  · rintro ⟨w, rfl⟩
    funext i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨w i, rfl⟩

/-- The span of a single residue vector. -/
def line (v : Residues n p) : Submodule (ZMod p) (Residues n p) :=
  Submodule.span (ZMod p) {v}

lemma mem_line_iff {v w : Residues n p} :
    w ∈ line v ↔ ∃ a : ZMod p, a • v = w :=
  Submodule.mem_span_singleton

lemma mem_line_iff_zsmul {v w : Residues n p} :
    w ∈ line v ↔ ∃ k : ℤ, k • v = w := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨k, by simpa only [Int.cast_smul_eq_zsmul] using ha⟩
  · rintro ⟨k, hk⟩
    exact ⟨(k : ZMod p), by simpa only [Int.cast_smul_eq_zsmul] using hk⟩

variable [Fact p.Prime]

/-- The modular dot product, regarded as a linear functional in its second input. -/
def dot (a : Residues n p) : Residues n p →ₗ[ZMod p] ZMod p where
  toFun v := ∑ i, a i * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

@[simp] lemma dot_apply (a v : Residues n p) : dot a v = ∑ i, a i * v i := by
  unfold dot
  rfl

lemma dot_surjective {a : Residues n p} (ha : a ≠ 0) : Function.Surjective (dot a) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  intro b
  refine ⟨Pi.single i ((a i)⁻¹ * b), ?_⟩
  rw [dot_apply, Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma line_smul {a : ZMod p} (ha : a ≠ 0) (v : Residues n p) :
    line (a • v) = line v :=
  Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha) v

lemma line_finrank {v : Residues n p} (hv : v ≠ 0) :
    Module.finrank (ZMod p) (line v) = 1 :=
  finrank_span_singleton hv

lemma card_residues : Fintype.card (Residues n p) = p ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

lemma natCard_submodule (U : Submodule (ZMod p) (Residues n p)) :
    Nat.card U = p ^ Module.finrank (ZMod p) U := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

lemma card_line {v : Residues n p} (hv : v ≠ 0) : Nat.card (line v) = p := by
  rw [natCard_submodule, line_finrank hv, pow_one]

lemma card_dot_ker {a : Residues n p} (ha : a ≠ 0) :
    Nat.card (LinearMap.ker (dot a)) = p ^ (n - 1) := by
  rw [natCard_submodule]
  congr 1
  have h := (dot a).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (dot_surjective ha), finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

lemma card_nonzeroVector : Fintype.card (NonzeroVector n p) = p ^ n - 1 := by
  rw [Fintype.card_subtype_compl (fun v : Residues n p ↦ v = 0),
    Fintype.card_subtype_eq, card_residues]

/-- The nonzero vectors of a subspace, sampled inside the ambient nonzero vectors. -/
lemma card_nonzero_in (U : Submodule (ZMod p) (Residues n p)) :
    Nat.card {v : NonzeroVector n p // (v : Residues n p) ∈ U} = Nat.card U - 1 := by
  classical
  let e : {v : NonzeroVector n p // (v : Residues n p) ∈ U} ≃ {x : U // x ≠ 0} :=
    { toFun v := ⟨⟨v.1.1, v.2⟩, fun h ↦ v.1.2 (congrArg Subtype.val h)⟩
      invFun x := ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, x.1.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let := Fintype.ofFinite U
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun v : U ↦ v = 0), Fintype.card_subtype_eq]

/-- A direction is an actual one-dimensional linear subspace. -/
@[ext] structure Direction (n p : ℕ) [Fact p.Prime] where
  space : Submodule (ZMod p) (Residues n p)
  finrank_eq : Module.finrank (ZMod p) space = 1

instance : Finite (Direction n p) :=
  Finite.of_injective (fun U : Direction n p ↦ (U.space : Set (Residues n p)))
    (fun _ _ h ↦ Direction.ext (SetLike.coe_injective h))

noncomputable instance : Fintype (Direction n p) := Fintype.ofFinite _

/-- The direction represented by a nonzero vector. -/
def direction (v : NonzeroVector n p) : Direction n p where
  space := line v.1
  finrank_eq := line_finrank v.2

@[simp] lemma direction_space (v : NonzeroVector n p) :
    (direction v).space = line v.1 := by
  unfold direction
  rfl

lemma direction_eq_iff (v : NonzeroVector n p) (U : Direction n p) :
    direction v = U ↔ v.1 ∈ U.space := by
  constructor
  · rintro rfl
    rw [direction_space]
    exact mem_line_iff.mpr ⟨1, one_smul _ _⟩
  · intro h
    have hs : line v.1 ≤ U.space := by
      intro x hx
      obtain ⟨a, rfl⟩ := mem_line_iff.mp hx
      exact (U.space).smul_mem a h
    have he := Submodule.eq_of_le_of_finrank_eq hs
      ((line_finrank v.2).trans U.finrank_eq.symm)
    exact Direction.ext (by simpa only [direction_space] using he)

lemma card_direction_fiber (U : Direction n p) :
    Nat.card {v : NonzeroVector n p // direction v = U} = p - 1 := by
  rw [show (fun v : NonzeroVector n p ↦ direction v = U) =
      (fun v : NonzeroVector n p ↦ v.1 ∈ U.space) from
      funext (fun v ↦ propext (direction_eq_iff v U))]
  rw [card_nonzero_in, natCard_submodule, U.finrank_eq, pow_one]

end GDD.External.GFH
