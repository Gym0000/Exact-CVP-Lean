module

public import CVP.Poisson
import Mathlib.Tactic.Positivity

/-!
# Independent ordered substreams from a marked Poisson list

We disintegrate over the tag of the first record. For a fixed tuple
of target lists the contribution of tag i is proportional to the
length of target list i. The sum of these lengths is the whole input
length. This counts all interleavings, including repeated values, without
introducing arrival times or conditioning independent lists on a fixed total.
-/

@[expose] public section
noncomputable section

namespace CVP.Poisson

open scoped NNReal ENNReal
open Finset

variable {α ι : Type*} [DecidableEq ι]

private def front (i : ι) (a : α) (xs : ι → List α) :=
  Function.update xs i (a :: xs i)

private theorem split_cons (i : ι) (a : α) (xs : List (ι × α)) :
    split ((i, a) :: xs) = front i a (split xs) := by
  funext j
  by_cases h : i = j
  · subst j
    simp [split, PairStream.atKey, front]
  · simp [split, PairStream.atKey, front, h, Ne.symm h]

private theorem front_inj (i : ι) (a : α) (xs : ι → List α) (b : α) (ys : ι → List α)
    (he : front i a xs = front i b ys) : a = b ∧ xs = ys := by
  have h := congrFun he i
  simp only [front, Function.update_self, List.cons.injEq] at h
  refine ⟨h.1, ?_⟩
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ h.2
  · simpa only [front, Function.update_of_ne hj] using congrFun he j

private def next (p : PMF α) (q : PMF (ι → List α)) (i : ι) :=
  p.bind fun a => q.map (front i a)

private theorem next_nil (p : PMF α) (q : PMF (ι → List α)) (i : ι)
    (xs : ι → List α) (h : xs i = []) : next p q i xs = 0 := by
  rw [next, PMF.apply_eq_zero_iff, PMF.mem_support_bind_iff]
  rintro ⟨a, _, ha⟩
  obtain ⟨ys, _, eq⟩ := (PMF.mem_support_map_iff ..).mp ha
  have e := congrFun eq i
  simp only [front, Function.update_self, h, List.cons_ne_nil] at e

private theorem next_cons (p : PMF α) (q : PMF (ι → List α)) (i : ι)
    (xs : ι → List α) {a : α} {ys : List α} (h : xs i = a :: ys) :
    next p q i xs = p a * q (Function.update xs i ys) := by
  have e : front i a (Function.update xs i ys) = xs := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [front, Function.update_self, h]
    · simp only [front, Function.update_of_ne hj]
  exact (congrArg (next p q i) e.symm).trans (bind_map_pair p q _ (front_inj i) _ _)

variable [Fintype ι]

/-- Total number of positions in the ordered lists at all route labels. -/
def total (xs : ι → List α) : ℕ := ∑ i, (xs i).length

omit [DecidableEq ι] in
private theorem total_zero (xs : ι → List α) : total xs = 0 ↔ xs = (fun _ => []) := by
  simp [total, funext_iff]

private theorem total_cons (i : ι) (xs : ι → List α) {a : α} {ys : List α}
    (h : xs i = a :: ys) :
    total xs = total (Function.update xs i ys) + 1 := by
  unfold total
  rw [← add_sum_erase univ (fun j => (xs j).length) (mem_univ i),
    ← add_sum_erase univ (fun j => (Function.update xs i ys j).length) (mem_univ i),
    Function.update_self, h, List.length_cons]
  have e : (∑ j ∈ univ.erase i, (Function.update xs i ys j).length) =
      ∑ j ∈ univ.erase i, (xs j).length := by
    exact sum_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [e, Nat.add_right_comm]

private def joint (r : ℝ≥0) (p : PMF α) (xs : ι → List α) : ℝ≥0∞ :=
  ∏ i, stream r p (xs i)

private theorem joint_cons (r : ℝ≥0) (p : PMF α) (i : ι) (xs : ι → List α)
    {a : α} {ys : List α} (h : xs i = a :: ys) :
    (r : ℝ≥0∞) * p a * joint r p (Function.update xs i ys) =
      ((xs i).length : ℝ≥0∞) * joint r p xs := by
  unfold joint
  rw [← mul_prod_erase univ (fun j => stream r p (Function.update xs i ys j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => stream r p (xs j)) (mem_univ i),
    Function.update_self, h, List.length_cons, ← mul_assoc, ← mul_assoc, stream_cons]
  congr 1
  exact prod_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])

omit [DecidableEq ι] in
private theorem joint_empty (r : ℝ≥0) (p : PMF α) :
    joint r p (fun _ : ι => []) = count ((Fintype.card ι : ℝ≥0) * r) 0 := by
  simp only [joint, stream_nil, prod_const, card_univ, count_zero, NNReal.coe_mul,
    NNReal.coe_natCast, ← mul_neg, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]

variable [Nonempty ι]

private def family (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : PMF α) (n : ℕ) := (iid (tagged ι p) n).map split

private theorem family_succ (p : PMF α) (n : ℕ) :
    family ι p (n + 1) = (uniform ι).bind (next p (family ι p n)) := by
  unfold next
  simp only [family, iid, tagged, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, split_cons]

omit [DecidableEq ι] in
private theorem tagged_weight (r : ℝ≥0) (n : ℕ) (i : ι) :
    ((n + 1 : ℕ) : ℝ≥0∞) * count (↑(Fintype.card ι) * r) (n + 1) * uniform ι i =
      (r : ℝ≥0∞) * count (↑(Fintype.card ι) * r) n := by
  rw [count_succ, ENNReal.coe_mul, ENNReal.coe_natCast]
  have h : (Fintype.card ι : ℝ≥0∞) * uniform ι i = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  rw [← one_mul ((r : ℝ≥0∞) * _), ← h]
  ac_rfl

/-- At total length n+1, tag i can supply the first arrival precisely
when its target is nonempty. Removing this head gives a unique predecessor.
Its Poisson weight recovers the fraction proportional to this list's length. -/
private theorem first_tag (r : ℝ≥0) (p : PMF α) (n : ℕ)
    (ih : ∀ xs : ι → List α, count (↑(Fintype.card ι) * r) n * family ι p n xs =
      if total xs = n then joint r p xs else 0) (xs : ι → List α) (i : ι) :
    (r : ℝ≥0∞) * count (↑(Fintype.card ι) * r) n * next p (family ι p n) i xs =
      if total xs = n + 1 then (xs i).length * joint r p xs else 0 := by
  cases hi : xs i with
  | nil => simp [next_nil _ _ _ _ hi]
  | cons a ys =>
    rw [next_cons _ _ _ _ hi, total_cons i xs hi]
    simp only [Nat.add_right_cancel_iff]
    calc
      _ = (r : ℝ≥0∞) * p a *
          (count (↑(Fintype.card ι) * r) n * family ι p n (Function.update xs i ys)) := by ac_rfl
      _ = _ := by
        rw [ih]
        split
        · simpa only [hi] using joint_cons r p i xs hi
        · rw [mul_zero]

/-- Fixed-length interleaving law with its Poisson weight. The length
indicator is essential before mixing over the total number of arrivals. -/
theorem split_count (r : ℝ≥0) (p : PMF α) (n : ℕ) (xs : ι → List α) :
    count (↑(Fintype.card ι) * r) n * ((iid (tagged ι p) n).map split) xs =
      if total xs = n then ∏ i, stream r p (xs i) else 0 := by
  change count _ n * family ι p n xs = if total xs = n then joint r p xs else 0
  induction n generalizing xs with
  | zero =>
    change count _ 0 * (PMF.map split (PMF.pure ([] : List (ι × α)))) xs = _
    rw [PMF.pure_map]
    have nil : split ([] : List (ι × α)) = fun _ => [] := rfl
    rw [nil]
    by_cases h : xs = (fun _ => [])
    · subst xs
      rw [PMF.pure_apply_self, mul_one, ite_eq_left ((total_zero _).mpr rfl), joint_empty]
    · rw [PMF.pure_apply_of_ne _ _ h, mul_zero, ite_eq_right (mt (total_zero xs).mp h)]
  | succ n ih =>
    refine (ENNReal.mul_right_inj
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top _)).mp ?_
    rw [family_succ, PMF.bind_apply, tsum_fintype, ← mul_assoc, mul_sum]
    calc
      _ = ∑ i, if total xs = n + 1 then ((xs i).length : ℝ≥0∞) * joint r p xs else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← mul_assoc, tagged_weight]
        exact first_tag r p n ih xs i
      _ = _ := by
        by_cases he : total xs = n + 1
        · simp only [he, ↓reduceIte]
          rw [← sum_mul, ← Nat.cast_sum]
          change (total xs : ℝ≥0∞) * _ = _
          rw [he]
        · simp [he]

/-- Independent Poisson **lists**, preserving the complete relative order
inside each route. The tag type can be a group and side, a whole path,
or a prefix of a path. The record type need not be finite. -/
theorem split_uniform (r : ℝ≥0) (p : PMF α) (xs : ι → List α) :
    ((stream (↑(Fintype.card ι) * r) (tagged ι p)).map split) xs =
      ∏ i, stream r p (xs i) := by
  rw [stream, PMF.map_bind, PMF.bind_apply]
  simp only [split_count]
  rw [tsum_eq_single (total xs)]
  · exact ite_eq_left rfl
  · intro n hn
    exact ite_eq_right (Ne.symm hn)

theorem split_uniform_real (r : ℝ≥0) (p : PMF α) (xs : ι → List α) :
    (((stream (↑(Fintype.card ι) * r) (tagged ι p)).map split) xs).toReal =
      ∏ i, (stream r p (xs i)).toReal := by
  rw [split_uniform, ENNReal.toReal_prod]

end CVP.Poisson
