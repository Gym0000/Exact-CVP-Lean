import Mathlib

/-!
# Computing a longest prefix

A length in `Fin (n+1)` also represents the full prefix. The scan stops
at the first failure. It reads no comparisons from the remaining suffix.
-/

namespace CVPRelease.ShortRank

/-- The first failing index, with `n` as the value when all tests pass.
Explicit zero indices keep the executable definition axiom-free. -/
def firstFailure : {n : ℕ} → (Fin n → Bool) → Fin (n + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ _⟩
  | n + 1, test =>
    if test ⟨0, Nat.zero_lt_succ _⟩ then (firstFailure (n := n) fun i => test i.succ).succ
    else ⟨0, Nat.zero_lt_succ _⟩

variable {n k : ℕ}

/-- A candidate length is reached exactly when every earlier test succeeds. -/
theorem le_firstFailure_iff (test : Fin n → Bool) :
    k ≤ (firstFailure test).val ↔ k ≤ n ∧ ∀ i : Fin n, i.val < k → test i = true := by
  induction n generalizing k with
  | zero => simp [firstFailure]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [firstFailure, Fin.mk_zero]
      by_cases h : test 0 = true
      · rw [ite_eq_left h, Fin.val_succ, Nat.succ_le_succ_iff, ih, Nat.succ_le_succ_iff]
        refine and_congr_right fun _ => ⟨fun hp i => ?_, fun hp i hi => hp i.succ ?_⟩
        · induction i using Fin.cases with
          | zero => exact fun _ => h
          | succ j => exact fun hj => hp j (Nat.lt_of_succ_lt_succ hj)
        · exact Nat.succ_lt_succ hi
      · rw [ite_eq_right h]
        exact iff_of_false (Nat.not_succ_le_zero k)
          (fun hp => h (hp.2 0 (Nat.zero_lt_succ k)))

/-- If the scan did not exhaust the input, the next test is false. -/
theorem firstFailure_false (test : Fin n → Bool) (h : (firstFailure test).val < n) :
    test ⟨(firstFailure test).val, h⟩ = false := by
  by_contra! ht
  have hall := ((le_firstFailure_iff test).mp le_rfl).2
  apply (Nat.lt_irrefl (firstFailure test).val)
  apply (le_firstFailure_iff test).mpr
  refine ⟨h, fun i hi => ?_⟩
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with he | hl
  · rw [show i = ⟨(firstFailure test).val, h⟩ from Fin.ext he]
    simpa using ht
  · exact hall i hl

/-- Executable with any decidable comparison of squared lengths, for example
on natural numbers or rationals. Equality passes the test. -/
def squaredPrefix {α : Type*} [LE α] [DecidableLE α] (q : Fin n → α) (bound : α) :
    Fin (n + 1) :=
  firstFailure fun i => decide (q i ≤ bound)

section Squared

variable {α : Type*} [LE α] [DecidableLE α] (q : Fin n → α) (bound : α)

theorem le_squaredPrefix_iff :
    k ≤ (squaredPrefix q bound).val ↔ k ≤ n ∧ ∀ i : Fin n, i.val < k → q i ≤ bound := by
  simp only [squaredPrefix, le_firstFailure_iff, decide_eq_true_eq]

theorem squaredPrefix_pass {i : Fin n} (hi : i.val < (squaredPrefix q bound).val) :
    q i ≤ bound :=
  ((le_squaredPrefix_iff q bound).mp le_rfl).2 i hi

theorem squaredPrefix_fail (h : (squaredPrefix q bound).val < n) :
    ¬q ⟨(squaredPrefix q bound).val, h⟩ ≤ bound :=
  of_decide_eq_false (firstFailure_false (fun i => decide (q i ≤ bound)) h)

/-- This specification also covers zero length and a tie at the last index. -/
theorem squaredPrefix_eq_iff :
    (squaredPrefix q bound).val = k ↔ k ≤ n ∧
      (∀ i : Fin n, i.val < k → q i ≤ bound) ∧
      ∀ h : k < n, ¬q ⟨k, h⟩ ≤ bound := by
  constructor
  · rintro rfl
    exact ⟨Nat.le_of_lt_succ (squaredPrefix q bound).isLt,
      fun _ hi => squaredPrefix_pass q bound hi, squaredPrefix_fail q bound⟩
  · rintro ⟨hk, hpass, hfail⟩
    refine le_antisymm ?_ ((le_squaredPrefix_iff q bound).mpr ⟨hk, hpass⟩)
    by_contra! h
    have hkn := h.trans_le (Nat.le_of_lt_succ (squaredPrefix q bound).isLt)
    exact hfail hkn (squaredPrefix_pass q bound (i := ⟨k, hkn⟩) h)

/-- Exact encodings can be changed without changing the returned length. -/
theorem squaredPrefix_congr {β : Type*} [LE β] [DecidableLE β] (q' : Fin n → β) (bound' : β)
    (h : ∀ i, q i ≤ bound ↔ q' i ≤ bound') :
    squaredPrefix q bound = squaredPrefix q' bound' := by
  unfold squaredPrefix
  congr 1
  funext i
  simp only [h]

end Squared

/-- Compute the cut from squared GS lengths, the rank budget, and `s²`.
The squared threshold is `(2n)² * s²`, so no square roots or divisions
are needed in the data type. -/
def shortPrefix {α : Type*} [Semiring α] [LE α] [DecidableLE α]
    (q : Fin n → α) (budget : ℕ) (sSq : α) : Fin (n + 1) :=
  squaredPrefix q (((budget : α) + budget) ^ 2 * sSq)

end CVPRelease.ShortRank
