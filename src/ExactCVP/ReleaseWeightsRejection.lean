import ExactCVP.ReleaseWeightsBits

/-!
# Exact finite law of bounded first-acceptance sampling

A failed first block leaves a full, uniformly averaged tail. Solving that
recursion gives one common success factor for every integer in the range.
-/

namespace CVPRelease.Weights

open Finset

variable {m r N : ℕ} {β : Type*}

/-- Exhaustion occurs exactly when all attempts are outside the range. -/
theorem firstAccepted_none_iff (x : Tape m r) :
    firstAccepted m x = none ↔ ∀ i, m ≤ word (x i) := by
  induction r with
  | zero => simp [firstAccepted]
  | succ r ih =>
    rw [firstAccepted]
    split
    · rename_i h
      exact iff_of_false (by simp) (fun hall => (hall 0).not_gt h)
    · rename_i h
      rw [ih]
      constructor
      · intro ht i
        cases i using Fin.cases with
        | zero => exact le_of_not_gt h
        | succ j => exact ht j
      · exact fun hall i => hall i.succ

/-- A successful output comes from the earliest in-range block. -/
theorem firstAccepted_some_iff (x : Tape m r) (t : Fin m) :
    firstAccepted m x = some t ↔
      ∃ i, word (x i) = t.val ∧ ∀ j, j < i → m ≤ word (x j) := by
  induction r with
  | zero => simp [firstAccepted]
  | succ r ih =>
    rw [firstAccepted]
    split
    · rename_i h
      rw [Option.some.injEq, Fin.ext_iff]
      constructor
      · intro he
        exact ⟨0, he, fun j hj => (Fin.not_lt_zero j hj).elim⟩
      · rintro ⟨i, hi, he⟩
        cases i using Fin.cases with
        | zero => exact hi
        | succ i => exact ((he 0 (Fin.succ_pos i)).not_gt h).elim
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨i, hi, he⟩
        refine ⟨i.succ, hi, ?_⟩
        intro j hj
        cases j using Fin.cases with
        | zero => exact le_of_not_gt h
        | succ j => exact he j (Fin.succ_lt_succ_iff.mp hj)
      · rintro ⟨i, hi, he⟩
        cases i using Fin.cases with
        | zero => exact (h (hi ▸ t.isLt)).elim
        | succ i => exact ⟨i, hi, fun j hj => he j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩

theorem firstAccepted_step (hm : 0 < m) (r : ℕ) (g : Option (Fin m) → ℝ) :
    mean (fun x : Tape m (r + 1) => g (firstAccepted m x)) =
      (1 - reject m) * mean (fun t => g (some t)) +
        reject m * mean (fun x : Tape m r => g (firstAccepted m x)) := by
  rw [mean_cons, ← mean_block hm (fun t => g (some t))]
  congr 1
  funext x
  by_cases h : word x < m
  · simp [firstAccepted, h]
    exact mean_const (α := Tape m r) (g (some ⟨word x, h⟩))
  · simp [firstAccepted, h]

/-- Exact mixture law on the full tape, with an arbitrary test on the result. -/
theorem firstAccepted_mean (hm : 0 < m) (r : ℕ) (g : Option (Fin m) → ℝ) :
    mean (fun x : Tape m r => g (firstAccepted m x)) =
      (1 - reject m ^ r) * mean (fun t => g (some t)) + reject m ^ r * g none := by
  induction r with
  | zero => simp [firstAccepted, mean_const]
  | succ r ih =>
    rw [firstAccepted_step hm, ih, pow_succ]
    ring

theorem exhaustion_prob (hm : 0 < m) (r : ℕ) :
    prob (@firstAccepted m r) {none} = reject m ^ r := by
  rw [prob, firstAccepted_mean hm r (hit {none})]
  simp [hit, mean]

theorem exhaustion_bound (hm : 0 < m) (r : ℕ) :
    prob (@firstAccepted m r) {none} ≤ (1 / 2 : ℝ) ^ r := by
  rw [exhaustion_prob hm]
  exact reject_pow_le hm r

/-- All successful integers have the same probability. -/
theorem accepted_prob (hm : 0 < m) (r : ℕ) (t : Fin m) :
    prob (@firstAccepted m r) {some t} = (1 - reject m ^ r) / m := by
  rw [prob, firstAccepted_mean hm r (hit {some t})]
  have h : (fun i : Fin m => hit {some t} (some i)) = fun i => if i = t then 1 else 0 := by
    funext i
    by_cases he : i = t <;> simp [hit, he]
  rw [h]
  simp [mean, hit, div_eq_mul_inv]

/-- Any observable of the draw has the exact mixture of the integer law
and the deterministic fallback. -/
theorem draw_mean {A : Fin N → ℕ} (hA : 0 < total A) (fallback : Fin N)
    (r : ℕ) (f : Fin N → ℝ) :
    mean (fun x : Tape (total A) r => f (draw A fallback x)) =
      (1 - reject (total A) ^ r) * weighted (fun i => A i) f +
        reject (total A) ^ r * f fallback := by
  let g : Option (Fin (total A)) → ℝ := fun o =>
    f (match o with | some t => ticket A t | none => fallback)
  change mean (fun x : Tape (total A) r => g (firstAccepted (total A) x)) = _
  rw [firstAccepted_mean hA, ← mean_ticket]

/-- The fallback contributes even when its index has zero integer mass. -/
theorem draw_law {A : Fin N → ℕ} (hA : 0 < total A) (fallback : Fin N)
    (r : ℕ) (decode : Fin N → β) (s : Set β) :
    prob (fun x : Tape (total A) r => decode (draw A fallback x)) s =
      (1 - reject (total A) ^ r) * law (fun i => A i) decode s +
        reject (total A) ^ r * hit s (decode fallback) :=
  draw_mean hA fallback r (fun i => hit s (decode i))

theorem draw_test_error {A : Fin N → ℕ} (hA : 0 < total A) (fallback : Fin N)
    (r : ℕ) {f : Fin N → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    |mean (fun x : Tape (total A) r => f (draw A fallback x)) -
      weighted (fun i => A i) f| ≤ reject (total A) ^ r := by
  have hpos : 0 < ∑ i, (A i : ℝ) := by rw [← total_cast]; exact_mod_cast hA
  have h := weighted_mem (w := fun i => A i) (fun _ => Nat.cast_nonneg _) hpos hf
  have hd : |f fallback - weighted (fun i => A i) f| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, (hf fallback).1, (hf fallback).2]
  rw [draw_mean hA, show ∀ a b c : ℝ, (1 - a) * b + a * c - b = a * (c - b)
    from fun a b c => by ring, abs_mul]
  have hp := pow_nonneg (reject_mem hA).1 r
  rw [abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp hd

end CVPRelease.Weights
