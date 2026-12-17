module

public import CVP.ParityMassPartner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace CVP.MassCard
theorem finite_mass_card_bound {C : Type*} [Fintype C]
    (m : C → ℝ) (F : Finset C) (W H : ℝ) (a d : ℕ)
    (hm : ∀ i, 0 ≤ m i) (_hW : 0 < W) (hH : 0 < H)
    (hsum : (∑ i, m i) ≤ (2 : ℝ) ^ a * W)
    (hWH : W ≤ (2 : ℝ) ^ (17 * d) * H)
    (hF : ∀ i ∈ F, H ≤ (2 : ℝ) ^ d * m i) :
    F.card ≤ 2 ^ (a + 18 * d) := by
  suffices (F.card : ℝ) ≤ (2 : ℝ) ^ (a + 18 * d) by
    exact_mod_cast this
  apply le_of_mul_le_mul_right _ hH
  calc
    (F.card : ℝ) * H = ∑ _i ∈ F, H := by simp
    _ ≤ ∑ i ∈ F, (2 : ℝ) ^ d * m i :=
      Finset.sum_le_sum hF
    _ = (2 : ℝ) ^ d * (∑ i ∈ F, m i) := by
      rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ d * (∑ i, m i) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ F) (fun i _ _ => hm i)
    _ ≤ (2 : ℝ) ^ d * (2 ^ a * W) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 : ℝ) ^ d * (2 ^ a * (2 ^ (17 * d) * H)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hWH (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (a + 18 * d) * H := by
      rw [show a + 18 * d = d + (a + 17 * d) by omega,
          pow_add, pow_add]
      ring

theorem summable_point_card_bound {X : Type*}
    (f : X → ℝ) (W : ℝ) (m w : ℕ)
    (hf : ∀ x, 0 ≤ f x) (hs : Summable f)
    (hsum : (∑' x, f x) ≤ (2 : ℝ) ^ m * W)
    (hW : W ≤ (2 : ℝ) ^ w) :
    {x | (1 : ℝ) / 2 ≤ f x}.Finite ∧
    {x | (1 : ℝ) / 2 ≤ f x}.ncard ≤ 2 ^ (m + w + 1) := by
  classical
  let S : Set X := {x | (1 : ℝ) / 2 ≤ f x}
  change S.Finite ∧ S.ncard ≤ 2 ^ (m + w + 1)
  have bound (T : Finset X) (hT : (↑T : Set X) ⊆ S) :
      T.card ≤ 2 ^ (m + w + 1) := by
    have h : (T.card : ℝ) * (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (m + w) := by
      calc
        (T.card : ℝ) * (1 / 2 : ℝ) = ∑ _x ∈ T, (1 / 2 : ℝ) := by
          simp
        _ ≤ ∑ x ∈ T, f x :=
          Finset.sum_le_sum (fun x hx => hT hx)
        _ ≤ ∑' x, f x := hs.sum_le_tsum T (fun x _ => hf x)
        _ ≤ (2 : ℝ) ^ m * W := hsum
        _ ≤ (2 : ℝ) ^ m * 2 ^ w :=
          mul_le_mul_of_nonneg_left hW (by positivity)
        _ = (2 : ℝ) ^ (m + w) := (pow_add _ _ _).symm
    suffices (T.card : ℝ) ≤ (2 : ℝ) ^ (m + w + 1) by
      exact_mod_cast this
    rw [pow_succ]
    linarith
  have hfin : S.Finite := by
    by_contra hinf
    have grow : ∀ n : ℕ, ∃ T : Finset X,
        (↑T : Set X) ⊆ S ∧ T.card = n := by
      intro n
      induction n with
      | zero => exact ⟨∅, by simp⟩
      | succ n ih =>
        obtain ⟨T, hT, hc⟩ := ih
        have hex : ∃ x ∈ S, x ∉ T := by
          by_contra! h
          exact hinf (T.finite_toSet.subset (fun x hx => h x hx))
        obtain ⟨x, hx, hxt⟩ := hex
        refine ⟨insert x T, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hx
          · exact hT hy
        · rw [Finset.card_insert_of_notMem hxt, hc]
    obtain ⟨T, hT, hc⟩ := grow (2 ^ (m + w + 1) + 1)
    have h := bound T hT
    rw [hc] at h
    omega
  refine ⟨hfin, ?_⟩
  have h := bound hfin.toFinset (by simp)
  rwa [← Set.ncard_coe_finset, hfin.coe_toFinset] at h

end CVP.MassCard
