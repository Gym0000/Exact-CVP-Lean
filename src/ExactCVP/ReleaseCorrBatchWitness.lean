import ExactCVP.ReleaseCorrBatchBoundary

/-! # Existence of a dirty entry image

These are input witnesses only. The runtime theorem starts from the supplied
memory and never executes a layout builder or a scratch initialization pass.
-/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At)
open Spec (Coeff Basis)
open Correction (Ready count)

variable {m n p q base e : ℕ} {P : Program}

private theorem row_words (xs : List (Coeff n)) (p : ℕ) :
    ∃ f : ℕ → ℤ, ∀ i x, xs[i]? = some x → ∀ j : Fin n, f (p+i*n+j.val) = x j := by
  induction xs generalizing p with
  | nil => exact ⟨0, fun i x h => by simp at h⟩
  | cons x xs ih =>
    obtain ⟨f, tail⟩ := ih (p+n)
    refine ⟨fun i => if h : p ≤ i ∧ i < p+n then x ⟨i-p, by omega⟩ else f i, ?_⟩
    rintro (_ | i) y hy j
    · obtain rfl := Option.some.inj hy
      dsimp only
      rw [dite_eq_left (by rw [Nat.zero_mul]; omega)]
      congr 1
      apply Fin.ext
      simp
    · dsimp only
      rw [dite_eq_right (by rw [Nat.succ_mul]; omega),
        show p+(i+1)*n+j.val = p+n+i*n+j.val by rw [Nat.succ_mul]; omega]
      exact tail i y hy j

/-- Only the three arguments and root words are specified inside the
gap. This witness permits every other gap word to be chosen independently. -/
private theorem gap_image (xs : List (Coeff n)) (buf : Buffers base p q xs.length n)
    (f : ℕ → ℤ) : ∃ g : ℕ → ℤ, g 100 = ↑p ∧ g 101 = ↑xs.length ∧ g 102 = ↑q ∧
      (∀ i x, xs[i]? = some x → ∀ j : Fin n, g (p+i*n+j.val) = x j) ∧
      ∀ i, (i < 100 ∨ 102 < i) → (i < p ∨ p+xs.length*n ≤ i) → g i = f i := by
  obtain ⟨words, rows⟩ := row_words xs p
  let g (i : ℕ) : ℤ :=
    if i = 100 then ↑p else if i = 101 then ↑xs.length else if i = 102 then ↑q
    else if p ≤ i ∧ i < p+xs.length*n then words i else f i
  have lo := buf.input
  refine ⟨g, by simp [g], by simp [g], by simp [g], ?_, ?_⟩
  · intro i x hi j
    have bound := Nat.mul_le_mul_right n (show i+1 ≤ xs.length from
      (List.getElem?_eq_some_iff.mp hi).choose)
    rw [Nat.succ_mul] at bound
    simp (disch := omega) only [g, ite_eq_right, ite_eq_left, rows i x hi j]
  · intro i _ _
    simp (disch := omega) only [g, ite_eq_right]

/-- Supply a witness for any placed program and any admissible buffer
placement. Even unused output cells may contain arbitrary signed words. -/
theorem dirty_batch (place : At P e (program e))
    (B : Basis m n) (t : Fin m → ℚ) (c : Coeff n) (us xs : List (Coeff n))
    (cap clock peak : ℕ) (buf : Buffers base p q xs.length n) (f : ℕ → ℤ) :
    let M := count us+(base-30)+1
    let l := CVP.ResidentPack.layout m n M
    let cp := CVP.ResidentPack.cp n M
    let up := CVP.ResidentPack.up m n M
    ∃ s z : State, ∃ k, s.pc = e ∧ s.time = clock ∧ s.peak = peak ∧
      Ready B t c us l base cp up s.mem ∧
      (∀ i, 30 ≤ i → i < base → (i < 100 ∨ 102 < i) →
        (i < p ∨ p+xs.length*n ≤ i) → s.mem i = f i) ∧
      (∀ i, base ≤ i → i < base+count us → s.mem i = f i) ∧
      (∀ i, base+count us+8 ≤ i → i < cp → s.mem i = f i) ∧
      Execution (params B t us l base cp up cap xs e) P p q xs s z k := by
  intro M l cp up
  have lo := buf.input
  have endIn := buf.inputEnd
  have high : 258 ≤ base := by omega
  obtain ⟨g, gp, gk, gq, rows, other⟩ := gap_image xs buf f
  obtain ⟨u, ready, spill, fuel, old⟩ :=
    CorrFrame.resident B t c us cap (show 30 ≤ base by omega) g
  let s : State := ⟨e, u, false, clock, peak⟩
  have args : Args p xs.length q u :=
    ⟨(old.prior _ (by decide) (by omega)).trans gp, (old.prior _ (by decide) (by omega)).trans gk,
      (old.prior _ (by decide) (by omega)).trans gq⟩
  have input : Rows u p xs := by
    intro i x hi j
    have bound := Nat.mul_le_mul_right n (show i+1 ≤ xs.length from
      (List.getElem?_eq_some_iff.mp hi).choose)
    rw [Nat.succ_mul] at bound
    exact (old.prior _ (by omega) (by omega)).trans (rows i x hi j)
  obtain ⟨k, z, r⟩ := run_batch (s := s) place rfl ready high spill fuel args buf input
  refine ⟨s, z, k, rfl, rfl, rfl, ready, fun i low hi a b =>
    (old.prior i low hi).trans (other i a b), ?_, ?_, r⟩
  · intro i low hi
    exact (old.scores i low hi).trans (other i (.inr (by omega)) (.inr (by omega)))
  · intro i low hi
    exact (old.work i low hi).trans (other i (.inr (by omega)) (.inr (by omega)))

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.dirty_batch
