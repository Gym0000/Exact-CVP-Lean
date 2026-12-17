module

public import CVP.MidpointFiber
public import CVP.TreeError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace CVP.Histories

theorem weighted_mean_max_load
    {ι : Type*} {R : ℝ} {J : ℕ}
    (p : ℕ → ℝ) (w f : ℕ → ι → ℝ)
    (hR : 0 < R)
    (hp : ∀ j, 0 ≤ p j)
    (hbase : p 1 ≤ R⁻¹)
    (hw : ∀ j, 1 ≤ j → j < J → ∀ i, 0 ≤ w j i)
    (hsum : ∀ j, 1 ≤ j → j < J → HasSum (w j) 1)
    (hf : ∀ j, 1 ≤ j → j < J → ∀ i, 0 ≤ f j i ∧ f j i ≤ p j)
    (hrec : ∀ j, 1 ≤ j → j < J →
      R * (p (j + 1)) ^ 2 = ∑' i, w j i * f j i) :
    ∀ j, 1 ≤ j → j ≤ J → p j ≤ R⁻¹ := by
  intro j
  induction j with
  | zero =>
      intro hj _
      omega
  | succ j ih =>
      intro hj hjJ
      by_cases hj0 : j = 0
      · subst j
        exact hbase
      have hj1 : 1 ≤ j := by omega
      have hjlt : j < J := by omega
      have hprev : p j ≤ R⁻¹ := ih hj1 (by omega)
      -- The summable majorant has sum p j.
      have hmajor : HasSum (fun i => w j i * p j) (p j) := by
        simpa only [one_mul] using
          (hsum j hj1 hjlt).mul_right (p j)
      have hnonneg : ∀ i, 0 ≤ w j i * f j i := by
        intro i
        exact mul_nonneg (hw j hj1 hjlt i) (hf j hj1 hjlt i).1
      have hdom : ∀ i, w j i * f j i ≤ w j i * p j := by
        intro i
        exact mul_le_mul_of_nonneg_left
          (hf j hj1 hjlt i).2 (hw j hj1 hjlt i)
      -- Product summability follows by comparison.
      have hprod : Summable (fun i => w j i * f j i) :=
        Summable.of_nonneg_of_le hnonneg hdom hmajor.summable
      have hbound : R * (p (j + 1)) ^ 2 ≤ R⁻¹ := by
        calc
          R * (p (j + 1)) ^ 2
              = ∑' i, w j i * f j i := hrec j hj1 hjlt
          _ ≤ ∑' i, w j i * p j :=
            hprod.tsum_le_tsum hdom hmajor.summable
          _ = p j := hmajor.tsum_eq
          _ ≤ R⁻¹ := hprev
      -- Close the induction without taking square roots.
      by_contra! hbad
      have hgt : 1 < R * p (j + 1) := by
        calc
          1 = R * R⁻¹ := (mul_inv_cancel₀ hR.ne').symm
          _ < R * p (j + 1) := mul_lt_mul_of_pos_left hbad hR
      have hstep : p (j + 1) ≤ R * (p (j + 1)) ^ 2 := by
        calc
          p (j + 1) = 1 * p (j + 1) := (one_mul _).symm
          _ ≤ R * p (j + 1) * p (j + 1) :=
            mul_le_mul_of_nonneg_right hgt.le (hp (j + 1))
          _ = R * (p (j + 1)) ^ 2 := by ring
      exact (not_lt_of_ge (hstep.trans hbound)) hbad

theorem label_mass_bound
    {R M : ℝ} {p : ℕ → ℝ} {j : ℕ} {mass : ℝ}
    (hR : 0 < R)
    (hM : 0 < M)
    (hpj : p j ≤ R⁻¹)
    (hmass : mass ≤ 2 * (R / M) * p j) :
    mass ≤ 2 / M := by
  calc
    mass ≤ 2 * (R / M) * p j := hmass
    _ ≤ 2 * (R / M) * R⁻¹ :=
      mul_le_mul_of_nonneg_left hpj (by positivity)
    _ = 2 / M := by
      field_simp [hR.ne', hM.ne']

end CVP.Histories
