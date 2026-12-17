module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Hitting one of many distinct labels with pairwise independent tests

Select N labels for the analysis, so the expected number of hits is one.
The pointwise inequality uses integrality and gives a division-free bound.
-/

public section
namespace CVP.AffineHash

open Finset
open scoped Classical

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

-- A sum of natural-valued indicators is a cardinality.
private lemma sampling_count {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then (1 : ℕ) else 0) = (s.filter p).card := by
  rw [← Finset.sum_filter]
  simp

-- The integer-valued second-moment inequality.
private lemma sampling_poly (k : ℕ) :
    3 * k ≤ k ^ 2 + 2 := by
  rcases k with _ | _ | k <;> nlinarith

theorem half_of_pairwise
    (f : Ω → I → Bool) (N : ℕ)
    (hN : 0 < N) (hcard : N ≤ Fintype.card I)
    (h₁ : ∀ i, (Finset.univ.filter (fun ω => f ω i = true)).card * N =
      Fintype.card Ω)
    (h₂ : ∀ i j, i ≠ j →
      (Finset.univ.filter
        (fun ω => f ω i = true ∧ f ω j = true)).card * N ^ 2 ≤
        Fintype.card Ω) :
    Fintype.card Ω ≤ 2 *
      (Finset.univ.filter (fun ω => ∃ i, f ω i = true)).card := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (show N ≤ (Finset.univ : Finset I).card by simpa using hcard)
  let M := Fintype.card Ω
  let X : Ω → I → ℕ := fun ω i => if f ω i = true then 1 else 0
  let Y : Ω → ℕ := fun ω => ∑ i ∈ s, X ω i

  have hX (i : I) : (∑ ω, X ω i) * N = M := by
    unfold X
    rw [sampling_count]
    exact h₁ i

  -- First moment.
  have hfirst : (∑ ω, Y ω) = M := by
    apply mul_right_cancel₀ (ne_of_gt hN)
    unfold Y
    rw [Finset.sum_comm, Finset.sum_mul]
    simp only [hX, Finset.sum_const, hs, nsmul_eq_mul]
    exact Nat.mul_comm _ _

  -- Uniform pair bound, with an extra diagonal contribution.
  have hpair (i j : I) :
      (∑ ω, X ω i * X ω j) * N ^ 2 ≤
        M + (if j = i then M * N else 0) := by
    by_cases hij : j = i
    · subst j
      have hd (ω : Ω) : X ω i * X ω i = X ω i := by
        cases h : f ω i <;> simp [X, h]
      simp only [hd, ↓reduceIte]
      rw [sq, ← mul_assoc, hX]
      omega
    · have hp (ω : Ω) :
          X ω i * X ω j =
            if f ω i = true ∧ f ω j = true then 1 else 0 := by
        cases hi : f ω i <;> cases hj : f ω j <;> simp [X, hi, hj]
      simp only [hp, ite_eq_right hij, add_zero]
      rw [sampling_count]
      exact h₂ i j (Ne.symm hij)

  -- Sum the pair bound over one row.
  have hrow (i : I) (hi : i ∈ s) :
      (∑ j ∈ s, ∑ ω, X ω i * X ω j) * N ^ 2 ≤ 2 * M * N := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ s, (M + (if j = i then M * N else 0)) :=
        Finset.sum_le_sum fun j _ => hpair i j
      _ = 2 * M * N := by
        rw [Finset.sum_add_distrib]
        simp [hs, hi, nsmul_eq_mul]
        ring

  -- Expand the square as a double sum.
  have hexpand (ω : Ω) :
      Y ω ^ 2 = ∑ i ∈ s, ∑ j ∈ s, X ω i * X ω j := by
    unfold Y
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]

  -- Second moment.
  have hsecond : (∑ ω, Y ω ^ 2) ≤ 2 * M := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hN 2)
    simp only [hexpand]
    rw [Finset.sum_comm, Finset.sum_mul]
    calc
      _ ≤ ∑ _i ∈ s, 2 * M * N := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.sum_comm]
        exact hrow i hi
      _ = 2 * M * N ^ 2 := by
        rw [Finset.sum_const, hs, nsmul_eq_mul, Nat.cast_id]
        ring

  -- Pointwise polynomial lower bound for the union indicator.
  have hpoint (ω : Ω) :
      3 * Y ω ≤ Y ω ^ 2 +
        2 * (if ∃ i, f ω i = true then 1 else 0) := by
    by_cases h : ∃ i, f ω i = true
    · rw [ite_eq_left h, mul_one]
      exact sampling_poly _
    · have hz : Y ω = 0 := by
        unfold Y
        refine Finset.sum_eq_zero fun i _ => ?_
        exact ite_eq_right (fun hi => h ⟨i, hi⟩)
      simp [hz, h]

  have h := Finset.sum_le_sum
    (s := (Finset.univ : Finset Ω)) (fun ω _ => hpoint ω)
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, hfirst, sampling_count] at h
  change M ≤ 2 *
    (Finset.univ.filter (fun ω => ∃ i, f ω i = true)).card
  omega

end CVP.AffineHash
