module

public import CVP.RelabelUniform
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite Bernoulli prefix of a uniform random slot order

Take a product mask and a separate uniform permutation. First enumerate
the true slots of the mask, then the false slots. Relabel all slots with
the independent permutation. The resulting order is uniform independently
of the count, and the exact set of prefix slots has the product law.
The real parameter and the initial reordering are used only in the proof.
-/

@[expose] public section
noncomputable section
namespace CVP.SlotPrefix

theorem perm_true_first (n : ℕ) (a : Fin n → Bool) :
    let k := (Finset.univ.filter fun i => a i = true).card
    ∃ σ : Equiv.Perm (Fin n), ∀ i, a (σ i) = true ↔ i.val < k := by
  classical
  intro k
  have hk : k ≤ n := by
    simpa only [Fintype.card_fin] using
      (Finset.card_le_univ (Finset.univ.filter fun i => a i = true))
  let p : Fin n → Prop := fun i => i.val < k
  let q : Fin n → Prop := fun i => a i = true
  -- The initial segment is equivalent to Fin k.
  let e : {i // p i} ≃ Fin k :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun j =>
        ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- The positive subtypes have equal cardinality.
  have h : Fintype.card {i // p i} = Fintype.card {i // q i} := by
    rw [Fintype.card_congr e, Fintype.card_fin, Fintype.card_subtype q]
  -- The complementary subtypes also have equal cardinality.
  have hc : Fintype.card {i // ¬ p i} =
      Fintype.card {i // ¬ q i} := by
    have heq := (Fintype.card_congr (Equiv.sumCompl p)).trans
      (Fintype.card_congr (Equiv.sumCompl q)).symm
    rw [Fintype.card_sum, Fintype.card_sum, h] at heq
    exact Nat.add_left_cancel heq
  -- Combine the two subtype equivalences.
  let f := Fintype.equivOfCardEq h
  let g := Fintype.equivOfCardEq hc
  refine ⟨(Equiv.sumCompl p).symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.sumCompl q)), ?_⟩
  intro i
  obtain ⟨x, rfl⟩ := (Equiv.sumCompl p).surjective i
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases x with
  | inl j => exact iff_of_true (f j).property j.property
  | inr j => exact iff_of_false (g j).property j.property

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Ω (I : Type*) := (I → Bool) × Equiv.Perm I

def w (p : ℝ) (a : I → Bool) : ℝ :=
  ∏ i, if a i then p else 1 - p

-- Each coordinate contributes p + (1 - p) = 1.
-- Distributing the product over the sums gives the total weight.
theorem sum_w (p : ℝ) :
    (∑ a : I → Bool, w p a) = 1 := by
  have h : (∑ t : Bool, if t then p else 1 - p) = 1 := by
    rw [Fintype.sum_bool]
    simp
  simpa only [w, h, Finset.prod_const_one] using
    (Fintype.prod_sum
      (fun (_ : I) (t : Bool) => if t then p else 1 - p)).symm

-- Permuting coordinates preserves the product defining the weight.
omit [DecidableEq I] in
theorem w_perm (p : ℝ) (b : I → Bool) (σ : Equiv.Perm I) :
    w p (b ∘ σ) = w p b := by
  exact Equiv.prod_comp σ (fun i => if b i then p else 1 - p)

-- For fixed σ and b, precisely one assignment a contributes.
omit [Fintype I] [DecidableEq I] in
theorem comp_symm_eq_iff (a b : I → Bool) (σ : Equiv.Perm I) :
    a ∘ σ.symm = b ↔ a = b ∘ σ := by
  constructor
  · intro h
    funext i
    simpa [Function.comp] using congrFun h (σ i)
  · intro h
    subst a
    funext i
    simp [Function.comp]

-- Swap the sums, select the unique assignment for each permutation,
-- and cancel the number of permutations against the denominator.
theorem sampling_law (p : ℝ) (b : I → Bool) :
    (∑ z : Ω I,
      if (z.1 ∘ z.2.symm) = b then
        w p z.1 / (Fintype.card (Equiv.Perm I) : ℝ)
      else 0) = w p b := by
  have hc : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm I))
  calc
    _ = ∑ _σ : Equiv.Perm I,
          w p b / (Fintype.card (Equiv.Perm I) : ℝ) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro σ _
        simp [comp_symm_eq_iff, w_perm]
    _ = w p b := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

variable {n : ℕ}
def order (a : Fin n → Bool) := (perm_true_first n a).choose

def length (a : Fin n → Bool) := (Finset.univ.filter fun i => a i = true).card

def joint (p : ℝ) (n : ℕ) :
    RelabelUniform.Model (Equiv.Perm (Fin n)) (Ω (Fin n)) where
  w z := w p z.1 / (Fintype.card (Equiv.Perm (Fin n)):ℝ)
  u z := z.2 * order z.1
  l z := length z.1
  e g := Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g)
  sum_w := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h : (Fintype.card (Equiv.Perm (Fin n)):ℝ) ≠ 0 := by positivity
    simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_w, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, one_mul, mul_inv_cancel₀ h]
  w_e _ _ := rfl
  l_e _ _ := rfl
  u_e _ _ := mul_assoc ..

def prefixMask (π : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) : Bool :=
  decide ((π.symm i).val < k)

theorem joint_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (z : Ω (Fin n)) :
    0 ≤ (joint p n).w z := by
  refine div_nonneg (Finset.prod_nonneg ?_) (Nat.cast_nonneg _)
  intro i _
  split
  · exact hp
  · exact sub_nonneg.mpr hp'

theorem prefix_eq (p : ℝ) (z : Ω (Fin n)) :
    prefixMask ((joint p n).u z) ((joint p n).l z) = z.1 ∘ z.2.symm := by
  funext i
  have e := (perm_true_first n z.1).choose_spec ((order z.1).symm (z.2.symm i))
  change z.1 (order z.1 _) = true ↔ _ at e
  rw [Equiv.apply_symm_apply] at e
  apply Bool.eq_iff_iff.mpr
  rw [prefixMask, decide_eq_true_eq]
  exact e.symm

theorem prefix_law (p : ℝ) (b : Fin n → Bool) :
    (∑ z, if prefixMask ((joint p n).u z) ((joint p n).l z) = b then
        (joint p n).w z else 0) = w p b := by
  simp_rw [prefix_eq]
  exact sampling_law p b

theorem uniform_order (p : ℝ) (π : Equiv.Perm (Fin n)) :
    (∑ z, if (joint p n).u z = π then (joint p n).w z else 0) =
      (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ :=
  RelabelUniform.output_uniform (joint p n) π

theorem independent_length (p : ℝ) (k : ℕ) (π : Equiv.Perm (Fin n)) :
    (∑ z, if (joint p n).l z = k ∧ (joint p n).u z = π then (joint p n).w z else 0) =
      (∑ z, if (joint p n).l z = k then (joint p n).w z else 0) /
        (Fintype.card (Equiv.Perm (Fin n)):ℝ) :=
  RelabelUniform.output_given_length (joint p n) k π

end CVP.SlotPrefix
