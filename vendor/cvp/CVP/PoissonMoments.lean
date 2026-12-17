module

public import CVP.Poisson
public import CVP.PairMoments
import Mathlib.Tactic.Ring

/-!
# Factorial intensities of one Poisson leaf

The marks may take values in an infinite alphabet. The use of nonnegative
tests and sums avoids extra assumptions on integrability or finite support.
In the second intensity the same mark may occur at two distinct positions.
-/

@[expose] public section
noncomputable section

namespace CVP.Poisson

open scoped NNReal ENNReal
open PairMoments
variable {α β : Type*}

/-- Size-bias the count and remove one position. This includes the
zero-rate case and tests which are infinite at some counts. -/
theorem size_bias (r : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, count r n * (n * f (n - 1))) =
      (r : ℝ≥0∞) * ∑' n : ℕ, count r n * f n := by
  have h : Function.support (fun n : ℕ => count r n * (n * f (n - 1))) ⊆
      Set.range Nat.succ := by
    rw [Function.support_subset_iff']
    intro n h
    have : n = 0 := by rw [Nat.mem_range_succ] at h; omega
    simp [this]
  rw [← Nat.succ_injective.tsum_eq h, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Nat.succ_sub_one, ← mul_assoc, mul_comm (count r n.succ), Nat.succ_eq_add_one, count_succ,
    mul_assoc]

theorem first_count (r : ℝ≥0) :
    (∑' n : ℕ, count r n * n) = (r : ℝ≥0∞) := by
  simpa only [mul_one, PMF.tsum_coe] using size_bias r (fun _ => 1)

theorem second_count (r : ℝ≥0) :
    (∑' n : ℕ, count r n * (n * ((n - 1 : ℕ) : ℝ≥0∞))) = (r : ℝ≥0∞) ^ 2 := by
  rw [sq, ← first_count r]
  exact (size_bias r (fun n => n)).trans (by rw [first_count])

theorem avg_pure (x : α) (f : α → ℝ≥0∞) : avg (PMF.pure x) f = f x := by
  rw [avg, tsum_eq_single x, PMF.pure_apply_self, one_mul]
  intro y hy
  rw [PMF.pure_apply_of_ne _ _ hy, zero_mul]

theorem avg_bind (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    avg (p.bind q) f = avg p (fun a => avg (q a) f) := by
  simp only [avg, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
    mul_assoc]
  exact tsum_comm

theorem avg_map (p : PMF α) (F : α → β) (f : β → ℝ≥0∞) :
    avg (p.map F) f = avg p (fun a => f (F a)) := by
  simp only [PMF.map, avg_bind, Function.comp_apply, avg_pure]

theorem avg_const (p : PMF α) (a : ℝ≥0∞) : avg p (fun _ => a) = a := by
  simp only [avg, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem iid_first (p : PMF α) (n : ℕ) (f : α → ℝ≥0∞) :
    avg (iid p n) (fun xs => PairMoments.total xs f) = n * avg p f := by
  induction n with
  | zero => simp only [iid, avg_pure, total_nil, Nat.cast_zero, zero_mul]
  | succ n ih =>
    simp only [iid, avg_bind, avg_map, total_cons, avg_add, avg_const, ih, Nat.cast_succ]
    rw [add_mul, one_mul, add_comm]

theorem distinctSum_eq_off (g : α → α → ℝ≥0∞) (xs : List α) :
    distinctSum g xs = off xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [distinctSum, off, ih]; rfl

private theorem factorial_succ (n : ℕ) :
    (n : ℝ≥0∞) + n + n * ((n - 1 : ℕ) : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one]
    push_cast
    ring

theorem iid_second (p : PMF α) (n : ℕ) (g : α → α → ℝ≥0∞) :
    avg (iid p n) (fun xs => off xs g) =
      ((n : ℝ≥0∞) * ((n - 1 : ℕ) : ℝ≥0∞)) * tensor p p g := by
  induction n with
  | zero => simp only [iid, avg_pure, off, Nat.cast_zero, zero_mul]
  | succ n ih =>
    simp only [iid, avg_bind, avg_map, off, avg_add, iid_first, ih, avg_const,
      avg_const_mul, Nat.succ_sub_one]
    change (n : ℝ≥0∞) * tensor p p g + n * tensor p p (fun x y => g y x) + _ = _
    rw [← tensor_swap p p g, ← add_mul, ← add_mul, factorial_succ]

/-- First intensity against any nonnegative test. -/
theorem first_intensity (r : ℝ≥0) (p : PMF α) (f : α → ℝ≥0∞) :
    (∑' xs, stream r p xs * (xs.map f).sum) = (r : ℝ≥0∞) * ∑' x, p x * f x := by
  change avg (stream r p) (fun xs => PairMoments.total xs f) = (r : ℝ≥0∞) * avg p f
  simp only [stream, avg_bind, iid_first, avg_mul]
  exact congrArg (· * avg p f) (first_count r)

/-- Second factorial intensity against a test on *ordered* pairs. -/
theorem second_intensity (r : ℝ≥0) (p : PMF α) (g : α → α → ℝ≥0∞) :
    (∑' xs, stream r p xs * distinctSum g xs) =
      (r : ℝ≥0∞) ^ 2 * ∑' x, p x * ∑' y, p y * g x y := by
  simp only [distinctSum_eq_off]
  change avg (stream r p) (fun xs => off xs g) = (r : ℝ≥0∞) ^ 2 * tensor p p g
  simp only [stream, avg_bind, iid_second, avg_mul]
  exact congrArg (· * tensor p p g) (second_count r)

/-- Exact base case of the pairing tree's moment induction. -/
theorem leaf_control (r : ℝ≥0) (p : PMF α) :
    Control (stream r p) (fun x => (r : ℝ≥0∞) * p x) 1 := by
  have first (f : α → ℝ≥0∞) :
      avg (stream r p) (fun xs => PairMoments.total xs f) =
        avg (fun x => (r : ℝ≥0∞) * p x) f := by
    simp only [avg, PairMoments.total, first_intensity, mul_assoc, ENNReal.tsum_mul_left]
  refine ⟨fun f => by rw [one_mul, first], fun f => (first f).le, ?_⟩
  intro g
  have h := second_intensity r p g
  simp only [distinctSum_eq_off] at h
  rw [avg, h, sq]
  simp only [tensor, avg, mul_assoc, ENNReal.tsum_mul_left]
  exact le_of_eq (by
    rw [← ENNReal.tsum_mul_left (a := (r : ℝ≥0∞))]
    congr 1
    exact tsum_congr fun x => mul_left_comm ..)

end CVP.Poisson
