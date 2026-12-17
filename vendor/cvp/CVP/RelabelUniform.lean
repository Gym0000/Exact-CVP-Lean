module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Uniform, length-independent output under a group of relabelings

A finite group `G` acts on a finite sample space `Ω` by weight-preserving bijections
`e g`, with `u (e g ω) = g * u ω`. Then, for every `k` and `y`,
`card G * P(l = k ∧ u = y) = P(l = k)`. So the output is uniform and independent of
the length, including lengths of probability zero. Probabilities are explicit finite sums.
-/

@[expose] public section
noncomputable section
open Finset

namespace CVP.RelabelUniform

/-- A finite weighted sample space with output `u`, length `l` and relabelings `e`. -/
structure Model (G Ω : Type*) [Group G] [Fintype Ω] where
  w : Ω → ℝ
  u : Ω → G
  l : Ω → ℕ
  e : G → Ω ≃ Ω
  sum_w : ∑ ω, w ω = 1
  w_e : ∀ g ω, w (e g ω) = w ω
  l_e : ∀ g ω, l (e g ω) = l ω
  u_e : ∀ g ω, u (e g ω) = g * u ω

variable {G Ω : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype Ω]

/-- The event may be any invariant predicate. -/
theorem card_mul_sum_eq (w : Ω → ℝ) (u : Ω → G) (P : Ω → Prop) [DecidablePred P]
    (e : G → Ω ≃ Ω) (hw : ∀ g ω, w (e g ω) = w ω) (hP : ∀ g ω, P (e g ω) ↔ P ω)
    (hu : ∀ g ω, u (e g ω) = g * u ω) (y : G) :
    (Fintype.card G : ℝ) * (∑ ω, if P ω ∧ u ω = y then w ω else 0)
      = ∑ ω, if P ω then w ω else 0 := by
  have shift : ∀ g z, (∑ ω, if P ω ∧ u ω = g * z then w ω else 0)
      = ∑ ω, if P ω ∧ u ω = z then w ω else 0 := by
    intro g z
    symm
    refine Fintype.sum_equiv (e g) (fun ω => if P ω ∧ u ω = z then w ω else 0)
      (fun ω => if P ω ∧ u ω = g * z then w ω else 0) (fun ω => ?_)
    show (if P ω ∧ u ω = z then w ω else 0)
      = if P (e g ω) ∧ u (e g ω) = g * z then w (e g ω) else 0
    exact if_congr (by rw [hP, hu, mul_right_inj]) (hw g ω).symm rfl
  have const : ∀ z, (∑ ω, if P ω ∧ u ω = z then w ω else 0)
      = ∑ ω, if P ω ∧ u ω = y then w ω else 0 := fun z => by
    have h := shift (z * y⁻¹) y
    rwa [inv_mul_cancel_right] at h
  have hconst : (∑ z : G, ∑ ω, if P ω ∧ u ω = z then w ω else 0)
      = ∑ _z : G, ∑ ω, if P ω ∧ u ω = y then w ω else 0 :=
    Finset.sum_congr rfl fun z _ => const z
  calc (Fintype.card G : ℝ) * (∑ ω, if P ω ∧ u ω = y then w ω else 0)
      = ∑ z : G, ∑ ω, (if P ω ∧ u ω = z then w ω else 0) := by
        rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ ω, ∑ z : G, (if P ω ∧ u ω = z then w ω else 0) := Finset.sum_comm
    _ = ∑ ω, (if P ω then w ω else 0) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : P ω <;> simp [h]

omit [DecidableEq G] in
theorem card_ne_zero_real : (Fintype.card G : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

variable (M : Model G Ω)

/-- Main identity, for every length `k` and output `y`. -/
theorem card_mul_joint (k : ℕ) (y : G) :
    (Fintype.card G : ℝ) * (∑ ω, if M.l ω = k ∧ M.u ω = y then M.w ω else 0)
      = ∑ ω, if M.l ω = k then M.w ω else 0 :=
  card_mul_sum_eq M.w M.u (fun ω => M.l ω = k) M.e M.w_e
    (fun g ω => Iff.of_eq (congrArg (· = k) (M.l_e g ω))) M.u_e y

/-- The output is uniform: `P(u = y) = 1 / card G`. -/
theorem output_uniform (y : G) :
    (∑ ω, if M.u ω = y then M.w ω else 0) = (Fintype.card G : ℝ)⁻¹ := by
  have h := card_mul_sum_eq M.w M.u (fun _ => True) M.e M.w_e (fun _ _ => Iff.rfl) M.u_e y
  simp only [true_and, ↓reduceIte, M.sum_w] at h
  calc (∑ ω, if M.u ω = y then M.w ω else 0)
      = (Fintype.card G : ℝ)⁻¹
          * ((Fintype.card G : ℝ) * ∑ ω, if M.u ω = y then M.w ω else 0) := by
        rw [inv_mul_cancel_left₀ card_ne_zero_real]
    _ = (Fintype.card G : ℝ)⁻¹ := by rw [h, mul_one]

/-- Uniform given any length (both sides are `0` if `P(l = k) = 0`). -/
theorem output_given_length (k : ℕ) (y : G) :
    (∑ ω, if M.l ω = k ∧ M.u ω = y then M.w ω else 0)
      = (∑ ω, if M.l ω = k then M.w ω else 0) / (Fintype.card G : ℝ) := by
  rw [eq_div_iff card_ne_zero_real, mul_comm]
  exact card_mul_joint M k y

/-- The output is independent of the length, also for null events. -/
theorem output_indep_length (k : ℕ) (y : G) :
    (∑ ω, if M.l ω = k ∧ M.u ω = y then M.w ω else 0)
      = (∑ ω, if M.l ω = k then M.w ω else 0) * ∑ ω, if M.u ω = y then M.w ω else 0 := by
  rw [output_given_length M k y, output_uniform M y, div_eq_mul_inv]

end CVP.RelabelUniform
