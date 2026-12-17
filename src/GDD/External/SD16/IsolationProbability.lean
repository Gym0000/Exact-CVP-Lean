module

public import GDD.External.SD16.Kernel
public import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.Prod

/-! # Uniform probabilities of modular linear constraints -/

public section

namespace GDD.External.SD16

variable {α ι : Type*} [Fintype α]

/-- Real probability of an event under one uniform draw from the finite ambient type. -/
@[expose] noncomputable def uniformProb (s : Set α) : ℝ := (s.ncard : ℝ) / Fintype.card α

lemma uniformProb_nonneg (s : Set α) : 0 ≤ uniformProb s := by
  unfold uniformProb
  positivity

lemma uniformProb_le_one (s : Set α) : uniformProb s ≤ 1 := by
  unfold uniformProb
  by_cases h : Fintype.card α = 0
  · simp [h]
  apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
  simpa only [Nat.card_eq_fintype_card, Nat.cast_le] using Set.ncard_le_card s

lemma uniformProb_mono {s t : Set α} (h : s ⊆ t) : uniformProb s ≤ uniformProb t := by
  unfold uniformProb
  exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard h) (by positivity)

@[simp] lemma uniformProb_empty : uniformProb (∅ : Set α) = 0 := by simp [uniformProb]

@[simp] lemma uniformProb_univ [Nonempty α] : uniformProb (Set.univ : Set α) = 1 := by
  simp [uniformProb, Nat.card_eq_fintype_card, Fintype.card_ne_zero]

lemma uniformProb_union_le (s t : Set α) : uniformProb (s ∪ t) ≤ uniformProb s + uniformProb t := by
  simp only [uniformProb, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_union_le s t) (by positivity)

lemma uniformProb_biUnion_le (s : Finset ι) (f : ι → Set α) :
    uniformProb (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, uniformProb (f i) := by
  simp only [uniformProb, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast s.set_ncard_biUnion_le f) (by positivity)

lemma uniformProb_biUnion_eq (s : Finset ι) (f : ι → Set α)
    (h : (↑s : Set ι).PairwiseDisjoint f) :
    uniformProb (⋃ i ∈ s, f i) = ∑ i ∈ s, uniformProb (f i) := by
  have he := s.finite_toSet.ncard_biUnion (fun i _ => Set.toFinite (f i)) h
  have hs := he.trans (finsum_mem_finset_eq_sum (fun i => (f i).ncard) s)
  simp only [uniformProb, ← Finset.sum_div, ← Nat.cast_sum]
  exact congrArg (fun m : ℕ => (m : ℝ) / Fintype.card α) hs

lemma uniformProb_sdiff {s t : Set α} (h : t ⊆ s) :
    uniformProb (s \ t) = uniformProb s - uniformProb t := by
  rw [uniformProb, Set.ncard_sdiff h, Nat.cast_sub (Set.ncard_le_ncard h)]
  simp only [uniformProb, sub_div]

lemma uniformProb_compl [Nonempty α] (s : Set α) : uniformProb sᶜ = 1 - uniformProb s := by
  rw [Set.compl_eq_univ_sdiff, uniformProb_sdiff (Set.subset_univ _), uniformProb_univ]

/-- All zero fibers of a surjective homomorphism on finite additive groups have reciprocal mass. -/
lemma uniformProb_zero_fiber {β : Type*} [AddGroup α] [AddGroup β] [Fintype β]
    (f : α →+ β) (hf : Function.Surjective f) :
    uniformProb {x | f x = 0} = (Fintype.card β : ℝ)⁻¹ := by
  classical
  let g : β → α := fun y => (hf y).choose
  have hg (y : β) : f (g y) = y := (hf y).choose_spec
  let e : α ≃ β × {x : α // f x = 0} :=
    { toFun := fun x => ⟨f x, ⟨-g (f x) + x, by rw [map_add, map_neg, hg, neg_add_cancel]⟩⟩
      invFun := fun y => g y.1 + y.2.val
      left_inv := by intro x; simp
      right_inv := by
        intro ⟨y, x⟩
        have he : f (g y + x.val) = y := by rw [map_add, hg, x.property, add_zero]
        apply Prod.ext he
        apply Subtype.ext
        simp [he] }
  have hcard : Fintype.card α = Fintype.card β * {x : α | f x = 0}.ncard := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    congr 1
    exact Set.fintypeCard_eq_ncard {x : α | f x = 0}
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
  rw [uniformProb, div_eq_iff hα]
  rw [hcard]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hβ, one_mul]

variable {n p : ℕ} [Fact p.Prime]

lemma uniformProb_dot_zero {a : GFH.Residues n p} (ha : a ≠ 0) :
    uniformProb {z | GFH.dot a z = 0} = 1 / (p : ℝ) := by
  change uniformProb {z | (GFH.dot a).toAddMonoidHom z = 0} = _
  rw [uniformProb_zero_fiber (GFH.dot a).toAddMonoidHom (GFH.dot_surjective ha), ZMod.card, one_div]

private lemma dot_pair_surjective {a b : GFH.Residues n p} (ha : a ≠ 0)
    (hab : ∀ c : ZMod p, c • a ≠ b) :
    Function.Surjective ((GFH.dot a).prod (GFH.dot b)) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! he
    exact ha (funext he)
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ b i / a i * a j := by
    by_contra! he
    exact hab (b i / a i) (funext fun i => (he i).symm)
  let e (k : Fin n) : GFH.Residues n p := Pi.single k 1
  have hd (c : GFH.Residues n p) (k : Fin n) : GFH.dot c (e k) = c k := by
    rw [GFH.dot_apply, Finset.sum_eq_single k]
    · simp [e]
    · intro l _ hl
      simp [e, Pi.single_eq_of_ne hl]
    · simp
  let w := e j - (a j / a i) • e i
  have hwa : GFH.dot a w = 0 := by
    simp [w, map_sub, hd, hi]
  have hwb : GFH.dot b w ≠ 0 := by
    simp only [w, map_sub, map_smul, hd, smul_eq_mul, sub_ne_zero]
    convert hj using 1
    ring
  intro ⟨u, v⟩
  obtain ⟨x, hx⟩ := GFH.dot_surjective ha u
  refine ⟨x + ((v - GFH.dot b x) / GFH.dot b w) • w, Prod.ext ?_ ?_⟩
  · change GFH.dot a (x + _) = u
    rw [map_add, map_smul, hwa, smul_zero, add_zero, hx]
  · change GFH.dot b (x + _) = v
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hwb]
    ring

lemma uniformProb_dot_pair_zero {a b : GFH.Residues n p} (ha : a ≠ 0)
    (hab : ∀ c : ZMod p, c • a ≠ b) :
    uniformProb {z | GFH.dot a z = 0 ∧ GFH.dot b z = 0} = 1 / (p : ℝ) ^ 2 := by
  have h := uniformProb_zero_fiber ((GFH.dot a).prod (GFH.dot b)).toAddMonoidHom
    (dot_pair_surjective ha hab)
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← pow_two, ← one_div] at h
  change uniformProb {z | (GFH.dot a z, GFH.dot b z) = 0} = _ at h
  simpa only [Prod.mk_eq_zero] using h

end GDD.External.SD16
