module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

public section

open Finset

namespace CVP.ListFailure

variable {Ω I : Type*} [Fintype Ω] [Fintype I]
variable {w : Ω → ℝ} {event : I → Ω → Prop} [∀ i ω, Decidable (event i ω)]

omit [Fintype Ω] in
/-- The joint-failure weight at `ω` is at most the sum of
the individual failure weights at `ω`. -/
lemma pointwise (s : Finset I) (ω : Ω) (hw : 0 ≤ w ω) :
    (if ∀ i ∈ s, event i ω then 0 else w ω)
      ≤ ∑ i ∈ s, (if event i ω then 0 else w ω) := by
  have hnn : ∀ i, 0 ≤ (if event i ω then (0:ℝ) else w ω) := fun i => by
    split_ifs <;> first | exact le_rfl | exact hw
  by_cases h : ∀ i ∈ s, event i ω
  · rw [ite_eq_left h]
    exact Finset.sum_nonneg (fun i _ => hnn i)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j, hj, hnj⟩ := h
    calc w ω = (if event j ω then 0 else w ω) := (ite_eq_right hnj).symm
      _ ≤ ∑ i ∈ s, (if event i ω then 0 else w ω) :=
          Finset.single_le_sum (f := fun i => if event i ω then (0:ℝ) else w ω)
            (fun i _ => hnn i) hj

/-- Union bound over an arbitrary finset of targets. -/
theorem union_finset (s : Finset I) (e : ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (h : ∀ i ∈ s, (∑ ω, if event i ω then 0 else w ω) ≤ e) :
    (∑ ω, if ∀ i ∈ s, event i ω then 0 else w ω) ≤ (s.card : ℝ) * e := by
  calc (∑ ω, if ∀ i ∈ s, event i ω then 0 else w ω)
      ≤ ∑ ω, ∑ i ∈ s, (if event i ω then 0 else w ω) :=
        Finset.sum_le_sum (fun ω _ => pointwise s ω (hw ω))
    _ = ∑ i ∈ s, ∑ ω, (if event i ω then 0 else w ω) := Finset.sum_comm
    _ ≤ ∑ i ∈ s, e := Finset.sum_le_sum h
    _ = (s.card : ℝ) * e := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Union bound over all targets of the finite type `I`. -/
theorem union_fintype (e : ℝ) (_he : 0 ≤ e) (hw : ∀ ω, 0 ≤ w ω)
    (h : ∀ i, (∑ ω, if event i ω then 0 else w ω) ≤ e) :
    (∑ ω, if ∀ i, event i ω then 0 else w ω) ≤ (Fintype.card I : ℝ) * e := by
  have key : ∀ ω, (if ∀ i, event i ω then (0:ℝ) else w ω)
      = (if ∀ i ∈ (univ : Finset I), event i ω then 0 else w ω) := fun ω => by
    by_cases hc : ∀ i, event i ω
    · rw [ite_eq_left hc, ite_eq_left (fun i _ => hc i)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc fun i => h' i (Finset.mem_univ i))]
  calc (∑ ω, if ∀ i, event i ω then 0 else w ω)
      = ∑ ω, (if ∀ i ∈ (univ : Finset I), event i ω then 0 else w ω) :=
        Finset.sum_congr rfl (fun ω _ => key ω)
    _ ≤ ((univ : Finset I).card : ℝ) * e :=
        union_finset univ e hw (fun i _ => h i)
    _ = (Fintype.card I : ℝ) * e := by rw [Finset.card_univ]

/-- Homogeneous exponent consequence: with at most `2^r` targets, each failing
with weight `≤ exp(-r - t)`, simultaneous failure has weight `≤ exp(-t)`. -/
theorem union_exp (s : Finset I) (r : ℕ) (t e : ℝ) (he0 : 0 ≤ e)
    (hw : ∀ ω, 0 ≤ w ω) (hcard : s.card ≤ 2 ^ r)
    (he : e ≤ Real.exp (-(r:ℝ) - t))
    (h : ∀ i ∈ s, (∑ ω, if event i ω then 0 else w ω) ≤ e) :
    (∑ ω, if ∀ i ∈ s, event i ω then 0 else w ω) ≤ Real.exp (-t) := by
  have h21 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h2 : (2:ℝ) ^ r ≤ (Real.exp 1) ^ r := by gcongr
  rw [← Real.exp_nat_mul, mul_one] at h2
  have hc : (s.card : ℝ) ≤ (2:ℝ) ^ r := by exact_mod_cast hcard
  calc (∑ ω, if ∀ i ∈ s, event i ω then 0 else w ω)
      ≤ (s.card : ℝ) * e := union_finset s e hw h
    _ ≤ (2:ℝ) ^ r * Real.exp (-(r:ℝ) - t) :=
        mul_le_mul hc he he0 (by positivity)
    _ ≤ Real.exp r * Real.exp (-(r:ℝ) - t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring

end CVP.ListFailure
