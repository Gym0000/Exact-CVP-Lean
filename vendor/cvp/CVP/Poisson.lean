module

public import CVP.PairStream
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson-length lists of independent records

This is a law used in the analysis of the online pairing tree. The
bounded algorithm generates neither a Poisson count nor random timestamps.
No distinctness assumptions are made on record values.
-/

@[expose] public section
noncomputable section

namespace CVP.Poisson

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Nat

variable {α β γ ι : Type*}

/-- The Poisson mass function, including the degenerate rate zero. -/
def count (r : ℝ≥0) : PMF ℕ := (poissonMeasure r).toPMF

theorem count_apply (r : ℝ≥0) (n : ℕ) :
    count r n = ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / (n)!) :=
  poissonMeasure_singleton r n

theorem count_zero (r : ℝ≥0) : count r 0 = ENNReal.ofReal (Real.exp (-r)) := by
  simp [count_apply]

/-- Size-bias recurrence in a form that never divides by the rate. -/
theorem count_succ (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) * count r (n + 1) = (r : ℝ≥0∞) * count r n := by
  rw [count_apply, count_apply, ← ENNReal.ofReal_natCast, ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul r.coe_nonneg]
  congr 1
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hn : (0 : ℝ) < (n)! := Nat.cast_pos.mpr (Nat.factorial_pos n)
  field_simp

/-- A fixed number of independent draws in order. -/
def iid (p : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => p.bind fun x => (iid p n).map (List.cons x)

/-- Draw the count first, then the entire ordered list. -/
def stream (r : ℝ≥0) (p : PMF α) : PMF (List α) := (count r).bind (iid p)

theorem bind_map_pair (p : PMF α) (q : PMF β) (f : α → β → γ)
    (inj : ∀ x y a b, f x y = f a b → x = a ∧ y = b) (x : α) (y : β) :
    (p.bind fun a => q.map (f a)) (f x y) = p x * q y := by
  classical
  rw [PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro b hb
      exact ite_eq_right (fun e => hb (inj _ _ _ _ e).2.symm)
  · intro a ha
    have hz : (q.map (f a)) (f x y) = 0 := by
      rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
      rintro ⟨b, _, he⟩
      exact ha (inj _ _ _ _ he).1
    rw [hz, mul_zero]

theorem iid_cons (p : PMF α) (n : ℕ) (x : α) (xs : List α) :
    iid p (n + 1) (x :: xs) = p x * iid p n xs :=
  bind_map_pair p (iid p n) List.cons (fun _ _ _ _ e => List.cons.inj e) x xs

theorem iid_length (p : PMF α) (n : ℕ) (xs : List α) (h : xs ∈ (iid p n).support) :
    xs.length = n := by
  induction n generalizing xs with
  | zero =>
    rw [iid, PMF.mem_support_pure_iff] at h
    simp [h]
  | succ n ih =>
    rw [iid, PMF.mem_support_bind_iff] at h
    obtain ⟨x, _, h⟩ := h
    obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    rw [List.length_cons, ih _ hy]

theorem stream_apply (r : ℝ≥0) (p : PMF α) (xs : List α) :
    stream r p xs = count r xs.length * iid p xs.length xs := by
  rw [stream, PMF.bind_apply, tsum_eq_single xs.length]
  intro n hn
  have hz : iid p n xs = 0 := (PMF.apply_eq_zero_iff ..).mpr
    (fun h => hn (iid_length p n xs h).symm)
  rw [hz, mul_zero]

theorem stream_nil (r : ℝ≥0) (p : PMF α) : stream r p [] = count r 0 := by
  simp [stream_apply, iid]

theorem stream_cons (r : ℝ≥0) (p : PMF α) (x : α) (xs : List α) :
    ((xs.length + 1 : ℕ) : ℝ≥0∞) * stream r p (x :: xs) =
      (r : ℝ≥0∞) * p x * stream r p xs := by
  rw [stream_apply, stream_apply, List.length_cons, iid_cons, ← mul_assoc, count_succ]
  ac_rfl

theorem length_law (r : ℝ≥0) (p : PMF α) :
    (stream r p).map List.length = count r := by
  have aux (n : ℕ) : (iid p n).map List.length = PMF.pure n := by
    ext k
    rw [PMF.map_apply]
    by_cases h : k = n
    · subst k
      rw [PMF.pure_apply_self, ← (iid p n).tsum_coe]
      apply tsum_congr
      intro xs
      by_cases hx : xs ∈ (iid p n).support
      · exact ite_eq_left (iid_length p n xs hx).symm
      · rw [(PMF.apply_eq_zero_iff ..).mpr hx, ite_self]
    · rw [PMF.pure_apply_of_ne _ _ h]
      refine (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) ?_).trans tsum_zero
      intro xs
      by_cases hx : xs ∈ (iid p n).support
      · exact ite_eq_right (fun eq => h (eq.trans (iid_length p n xs hx)))
      · rw [(PMF.apply_eq_zero_iff ..).mpr hx, ite_self]
  simp only [stream, PMF.map_bind, aux, PMF.bind_pure]

def uniform (ι : Type*) [Fintype ι] [Nonempty ι] : PMF ι :=
  PMF.ofFintype (fun _ => (Fintype.card ι : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- A fresh uniform tag independent of the record, on every draw. -/
def tagged (ι : Type*) [Fintype ι] [Nonempty ι] (p : PMF α) : PMF (ι × α) :=
  (uniform ι).bind fun i => p.map (Prod.mk i)

theorem tagged_apply [Fintype ι] [Nonempty ι] (p : PMF α) (i : ι) (x : α) :
    tagged ι p (i, x) = (Fintype.card ι : ℝ≥0∞)⁻¹ * p x :=
  bind_map_pair (uniform ι) p Prod.mk (fun _ _ _ _ h => Prod.mk.inj h) i x

/-- Project the routed stream using the online machine's own in-order operation. -/
def split [DecidableEq ι] (xs : List (ι × α)) (i : ι) : List α :=
  PairStream.atKey i xs

/-- Ordered pairs of different *positions*. Equal values are allowed. -/
def distinctSum (g : α → α → ℝ≥0∞) : List α → ℝ≥0∞
  | [] => 0
  | x :: xs =>
    (xs.map (g x)).sum + (xs.map (fun y => g y x)).sum + distinctSum g xs

end CVP.Poisson
