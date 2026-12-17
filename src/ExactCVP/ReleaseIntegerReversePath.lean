import ExactCVP.ReleaseIntegerReverseScan

/-!
# Execution on a single tape

The per-coordinate certificate records the stopping reason at the center
seen by that call. The prefix theorem compares two executions using only
bits through the last slot attempted in the first execution.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (tapeBound ratBits attempts indexBits coinBits nearest)

variable {d b w p : ℕ} {q : Fin d → ℚ}

/-- Number of bits through the last attempted pair, charging full slots
also when the index is out of range. -/
def usedBits (p : ℕ) (q a : ℚ) (x : Tape b) : ℕ :=
  trials p q a x * (indexBits q a p + coinBits p)

def usage (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x : Tape (tapeBits d w p)) (i : Fin d) : ℕ :=
  usedBits p (q i) (c i (before i (program w p q c x))) (Scalar.chunk (w := tapeBound w p) x i)

/-- Either the output was accepted at the first successful slot, or the
whole chunk's attempt budget was exhausted and the mode was returned. -/
structure Path (w p : ℕ) (q a : ℚ) (x : Tape (tapeBound w p)) (k : ℤ) : Prop where
  prefix_fits : needed p q a ≤ tapeBound w p
  value : k = draw p q a x
  stop : Stopped (attemptAt p q a x) (ScalarDomain.shifted a).mode (trials p q a x, k)
  positive : 0 < trials p q a x
  cap : trials p q a x ≤ attempts p
  slots : usedBits p q a x ≤ needed p q a
  window : k ∈ scalarWindow (.shifted a) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))

theorem draw_path {q : ℚ} (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p)
    (a : ℚ) (x : Tape (tapeBound w p)) : Path w p q a x (draw p q a x) := by
  have hs := stopped hq p a x
  rw [ScalarBounds.nearest_eq] at hs
  have h : 0 < trials p q a x ∧ trials p q a x ≤ attempts p ∧
      draw p q a x ∈ scalarWindow (.shifted a) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) := by
    rcases hs with ⟨j, _, hj, he⟩ | ⟨_, he⟩
    · change trials p q a x = j.val + 1 at he
      exact ⟨he.symm ▸ Nat.succ_pos _, he.trans_le j.isLt, attempt_window hq a x hj⟩
    · rw [Prod.mk.injEq] at he
      rw [he.1, he.2]
      exact ⟨ScalarBounds.attempts_pos _, le_rfl,
        scalarMode_mem_window _ (scalarCeilWidth_pos _) (scalarBudgetT_pos _)⟩
  refine ⟨needed_le hq hw hp _, rfl, hs, h.1, h.2.1, ?_, h.2.2⟩
  rw [needed_eq hq]
  exact Nat.mul_le_mul_right _ h.2.1

/-- The certificate uses the final strict suffix and the original chunk number. -/
theorem program_path (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (x : Tape (tapeBits d w p)) (i : Fin d) :
    let z := program w p q c x
    Path w p (q i) (c i (before i z)) (Scalar.chunk x i) (z i) := by
  dsimp only
  rw [program_apply]
  exact draw_path (hq i) (hw i) hp _ _

theorem usage_le (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (x : Tape (tapeBits d w p)) :
    let z := program w p q c x
    let lengths := fun i => needed p (q i) (c i (before i z))
    (∑ i, usage w p q c x i) ≤ ∑ i, lengths i ∧ (∑ i, lengths i) ≤ tapeBits d w p := by
  have h := program_path hq hw hp c x
  refine ⟨Finset.sum_le_sum fun i _ => (h i).slots,
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).prefix_fits).trans_eq ?_⟩
  simp [Reverse.tapeBits]

/-- Uniqueness of a proposed execution, checked one coordinate at a time.
A machine simulation can supply the equations in reverse order. -/
theorem program_eq_iff (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x : Tape (tapeBits d w p)) (z : State d) :
    program w p q c x = z ↔ ∀ i, z i =
      draw p (q i) (c i (before i z)) (Scalar.chunk (w := tapeBound w p) x i) := by
  constructor
  · rintro rfl
    exact program_apply _ _ _ _ _
  · intro h
    funext i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      rw [program_apply, before_congr ih]
      exact (h i).symm

private theorem scan_congr (s : Scalar.Params) (x y : Tape b)
    (h : ∀ j : Fin b, j.val < (s.run (takeBits s.bits x)).1 * (s.indexBits + s.h) →
      x j = y j) :
    s.run (takeBits s.bits x) = s.run (takeBits s.bits y) := by
  let step := fun t => s.attempt (Scalar.unpack s.indexBits s.h t)
  refine Reverse.scan_prefix (n := s.limit) step s.mode (takeBits s.bits x) (takeBits s.bits y) ?_
  intro j hj
  unfold Reverse.takeBits
  split
  · rename_i hfit
    exact h ⟨j.val, hfit⟩ hj
  · rfl

/-- Agreement on exactly the attempted slots suffices for both outputs of the scan. -/
theorem run_congr {q : ℚ} (hq : 0 < q) (p : ℕ) (a : ℚ) (x y : Tape b)
    (h : ∀ j : Fin b, j.val < usedBits p q a x → x j = y j) :
    run p q a x = run p q a y := by
  let s := IntegerSampler.plan q a (delta p)
  have he : s.indexBits + s.h = indexBits q a p + coinBits p := by
    unfold s
    rw [IntegerSampler.plan_eq, delta_eq, ScalarBounds.indexBits_eq hq,
      ← ScalarBounds.scalarBudgetCoinBits_eq]
    rfl
  refine scan_congr s x y ?_
  rw [he]
  exact h

/-- No agreement is required on skipped slots or on chunk padding. In
particular the two tapes need not have a common stopping schedule a priori. -/
theorem program_congr (hq : ∀ i, 0 < q i) (w p : ℕ) (c : Fin d → State d → ℚ)
    (x y : Tape (tapeBits d w p))
    (h : ∀ i (j : Fin (tapeBound w p)), j.val < usage w p q c x i →
      x (address i j) = y (address i j)) :
    program w p q c x = program w p q c y ∧ usage w p q c x = usage w p q c y := by
  have hs (i : Fin d) := run_congr (hq i) p (c i (before i (program w p q c x)))
    (Scalar.chunk (w := tapeBound w p) x i) (Scalar.chunk y i) (h i)
  have he : program w p q c y = program w p q c x :=
    (program_eq_iff ..).mpr fun i => (program_apply w p q c x i).trans (congrArg Prod.snd (hs i))
  refine ⟨he.symm, ?_⟩
  funext i
  unfold usage usedBits trials
  rw [he, hs i]

theorem program_eq_of_prefix (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (x y : Tape (tapeBits d w p))
    (h : ∀ i (j : Fin (tapeBound w p)),
      j.val < needed p (q i) (c i (before i (program w p q c x))) →
      x (address i j) = y (address i j)) :
    program w p q c x = program w p q c y :=
  (program_congr hq w p c x y (fun i j hj =>
    h i j (hj.trans_le (program_path hq hw hp c x i).slots))).1

#print axioms Path
#print axioms draw_path
#print axioms program_path
#print axioms usage_le
#print axioms program_eq_iff
#print axioms scan_congr
#print axioms run_congr
#print axioms program_eq_of_prefix

end CVPRelease.IntegerReverse
