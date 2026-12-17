module

public import CVP.TrialEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace CVP.TrialEvents


open Finset

/-- Lifting lemma: if each fiber `i` has total `q`-mass at least `|G| * p`, then the
`r`-weighted average of `q / |G|` over `I × G` is at least `p` times the total weight.
`r` need not sum to 1. -/
theorem lift_prob {I G : Type*} [Fintype I] [Fintype G] [Nonempty G]
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (q : I → G → ℝ) (_hq : ∀ i g, 0 ≤ q i g) (p : ℝ)
    (h : ∀ i, (Fintype.card G : ℝ) * p ≤ ∑ g, q i g) :
    p * (∑ i, r i) ≤ ∑ z : I × G, r z.1 * (q z.1 z.2 / Fintype.card G) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  -- regroup the product sum by the `I` coordinate
  have key : ∑ z : I × G, r z.1 * (q z.1 z.2 / Fintype.card G)
      = ∑ i, r i * ((∑ g, q i g) / Fintype.card G) := by
    simp only [Fintype.sum_prod_type, Finset.sum_div, Finset.mul_sum]
  rw [key, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : p ≤ (∑ g, q i g) / Fintype.card G := by
    rw [le_div_iff₀ hN]
    linarith [h i]
  calc p * r i = r i * p := mul_comm _ _
    _ ≤ r i * ((∑ g, q i g) / Fintype.card G) := mul_le_mul_of_nonneg_left hi (hr i)

/-- Fiber version: a base weight `w` on `Ω`, refined by a label `u : Ω → I` and an
output `v : Ω → G`, whose `(i, g)`-fiber mass times `|G|` equals `r i`. -/
theorem lift_prob_fiber {Ω I G : Type*} [Fintype Ω] [Fintype I] [Fintype G] [Nonempty G]
    [DecidableEq I] [DecidableEq G]
    (w : Ω → ℝ) (u : Ω → I) (v : Ω → G)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (q : I → G → ℝ) (hq : ∀ i g, 0 ≤ q i g) (p : ℝ)
    (h : ∀ i, (Fintype.card G : ℝ) * p ≤ ∑ g, q i g)
    (hw : ∀ i g, (Fintype.card G : ℝ) *
      (∑ x, if u x = i ∧ v x = g then w x else 0) = r i) :
    p * (∑ i, r i) ≤ ∑ x, w x * q (u x) (v x) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  -- each fiber has mass r i / |G|
  have hfib : ∀ i g,
      (∑ x, if u x = i ∧ v x = g then w x else 0) = r i / Fintype.card G := by
    intro i g
    rw [eq_div_iff hN.ne']
    linarith [hw i g]
  -- regroup the sum over Ω by fibers of (u, v)
  have regroup :
      ∑ z : I × G, (∑ x, if u x = z.1 ∧ v x = z.2 then w x else 0) * q z.1 z.2
        = ∑ x, w x * q (u x) (v x) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (u x, v x)]
    · simp
    · intro z _ hz
      have hne : ¬ (u x = z.1 ∧ v x = z.2) := by
        rintro ⟨h1, h2⟩
        exact hz (Prod.ext h1.symm h2.symm)
      rw [ite_eq_right hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [← regroup]
  calc p * ∑ i, r i
      ≤ ∑ z : I × G, r z.1 * (q z.1 z.2 / Fintype.card G) := lift_prob r hr q hq p h
    _ = ∑ z : I × G, (∑ x, if u x = z.1 ∧ v x = z.2 then w x else 0) * q z.1 z.2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hfib]
      ring

end CVP.TrialEvents
