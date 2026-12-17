import ExactCVP.ReleaseIntegerReverseCoin

/-!
# What the finite reader attempted

A slot is identified by its zero-based index, so the last successful slot
and exhaustion can be distinguished even when both the returned integer
and the number of trials agree. All the slot data below are executable.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (attempts indexBits coinBits count lower radius nearest)
open IntegerSampler (ticket)

variable {b p : ℕ} {q : ℚ}

/-- The actual scan, including the counter suppressed by `draw`. -/
def run (p : ℕ) (q a : ℚ) (x : Tape b) : ℕ × ℤ :=
  (IntegerSampler.plan q a (delta p)).run (takeBits (needed p q a) x)

def trials (p : ℕ) (q a : ℚ) (x : Tape b) : ℕ := (run p q a x).1

theorem run_pair (p : ℕ) (q a : ℚ) (x : Tape b) :
    run p q a x = (trials p q a x, draw p q a x) := rfl

/-- The two big-endian words from a potential slot, in tape order. -/
def roll (p : ℕ) (q a : ℚ) (x : Tape b) (j : Fin (attempts p)) :
    Scalar.Roll (indexBits q a p) (coinBits p) :=
  Scalar.unpack _ _ (Scalar.chunk (takeBits (ScalarBounds.tapeBits q a p) x) j)

/-- Strict tests on a pair of words, allowing separate index and coin widths. -/
def testWords {s h : ℕ} (size : ℕ) (value : ℕ → ℤ) (numerator : ℤ → ℕ)
    (u : Scalar.Roll s h) : Option ℤ :=
  if u.1.val < size then
    let k := value u.1.val
    if u.2.val < numerator k then some k else none
  else none

/-- A candidate is computed only at a valid index. -/
def attemptAt (p : ℕ) (q a : ℚ) (x : Tape b) (j : Fin (attempts p)) : Option ℤ :=
  testWords (count q a p) (fun i => lower a (radius q p) + i)
    (ticket q a (coinBits p)) (roll p q a x j)

theorem accepted_iff (p : ℕ) (q a : ℚ) (x : Tape b) (j : Fin (attempts p)) (k : ℤ) :
    let u := roll p q a x j
    attemptAt p q a x j = some k ↔ u.1.val < count q a p ∧
      k = lower a (radius q p) + u.1.val ∧ u.2.val < ticket q a (coinBits p) k := by
  unfold attemptAt testWords
  dsimp only
  split
  · split <;> simp_all [eq_comm]
  · simp_all

theorem rejected_iff (p : ℕ) (q a : ℚ) (x : Tape b) (j : Fin (attempts p)) :
    let u := roll p q a x j
    attemptAt p q a x j = none ↔ count q a p ≤ u.1.val ∨
      ticket q a (coinBits p) (lower a (radius q p) + u.1.val) ≤ u.2.val := by
  unfold attemptAt testWords
  dsimp only
  split
  · split <;> simp_all
  · simp_all

theorem attempt_mode_at (hq : 0 < q) (a : ℚ) (x : Tape b) (j : Fin (attempts p))
    (hi : (roll p q a x j).1.val < count q a p)
    (hm : lower a (radius q p) + (roll p q a x j).1.val = nearest a) :
    attemptAt p q a x j = some (nearest a) := by
  refine (accepted_iff ..).mpr ⟨hi, hm.symm, ?_⟩
  rw [ScalarBounds.nearest_eq, ticket_mode hq a (by unfold coinBits; omega : 0 < coinBits p)]
  exact (roll p q a x j).2.isLt

theorem attempt_window (hq : 0 < q) (a : ℚ) (x : Tape b) {j : Fin (attempts p)} {k : ℤ}
    (hk : attemptAt p q a x j = some k) :
    k ∈ scalarWindow (.shifted a) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) := by
  obtain ⟨hi, rfl, _⟩ := (accepted_iff ..).mp hk
  apply ScalarBounds.decode_mem (i := (roll p q a x j).1.val) hq
  rw [ScalarBounds.decode, ite_eq_left hi]

private def scanWords (n s h size : ℕ) (value : ℕ → ℤ) (numerator : ℤ → ℕ)
    (m : ℤ) (x : Tape b) : ℕ × ℤ :=
  Scalar.scanFrom (fun j : Fin n => testWords size value numerator
    (Scalar.unpack s h (Scalar.chunk (takeBits (n * (s + h)) x) j)))
    m n 0 (Nat.le_of_eq (Nat.zero_add _))

/-- Expand the record once, before changing the dependent tape lengths. -/
private theorem scan_params (s : Scalar.Params) (x : Tape b) :
    s.run (takeBits s.bits x) =
      scanWords s.limit s.indexBits s.h s.count s.value s.numerator s.mode x := rfl

theorem value_eq (hq : 0 < q) (a : ℚ) (p : ℕ) :
    scalarWindowValue (.shifted a) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) =
      fun u : ℕ => lower a (radius q p) + u := by
  funext u
  rw [scalarWindowValue, ScalarBounds.radius_eq hq, ScalarBounds.lower_eq]

/-- Integer schedule, integer endpoints, and the exact counter of the original plan. -/
theorem run_eq_scan (hq : 0 < q) (p : ℕ) (a : ℚ) (x : Tape b) :
    run p q a x = Scalar.scanFrom (attemptAt p q a x) (nearest a) (attempts p) 0
      (Nat.le_of_eq (Nat.zero_add _)) := by
  refine (scan_params (IntegerSampler.plan q a (delta p)) x).trans ?_
  rw [IntegerSampler.plan_eq, delta_eq]
  have hs : Nat.clog 2 (count q a p) = indexBits q a p := by
    rw [ScalarBounds.count_eq hq, ScalarBounds.indexBits_eq hq]
    rfl
  simp only [Scalar.Params.indexBits, ScalarBounds.scalarBudgetJ_dyadic,
    ScalarBounds.scalarBudgetCoinBits_eq, ← ScalarBounds.count_eq hq, hs, value_eq hq,
    ← ScalarBounds.nearest_eq]
  rfl

/-- The successful branch includes a possible success on the very last try. -/
def Stopped {n : ℕ} (f : Fin n → Option ℤ) (m : ℤ) (r : ℕ × ℤ) : Prop :=
  (∃ j : Fin n, (∀ l, l < j → f l = none) ∧ f j = some r.2 ∧ r.1 = j.val + 1) ∨
  ((∀ j, f j = none) ∧ r = (n, m))

private theorem scan_stopped {n : ℕ} (f : Fin n → Option ℤ) (m : ℤ)
    (left done : ℕ) (fit : done + left = n)
    (prev : ∀ j : Fin n, j.val < done → f j = none) :
    Stopped f m (Scalar.scanFrom f m left done fit.le) := by
  induction left generalizing done with
  | zero =>
    have he : done = n := fit
    rw [Scalar.scanFrom]
    exact .inr ⟨fun j => prev j (j.isLt.trans_eq he.symm), Prod.ext he rfl⟩
  | succ left ih =>
    let j : Fin n := ⟨done, by omega⟩
    rw [Scalar.scanFrom]
    cases hj : f j with
    | some k =>
      exact .inl ⟨j, prev, hj, rfl⟩
    | none =>
      apply ih (done + 1) (by omega)
      intro l hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h | h
      · exact prev _ h
      · exact (show l = j from Fin.ext h) ▸ hj

theorem stopped (hq : 0 < q) (p : ℕ) (a : ℚ) (x : Tape b) :
    Stopped (attemptAt p q a x) (nearest a) (trials p q a x, draw p q a x) := by
  rw [← run_pair, run_eq_scan hq]
  exact scan_stopped _ _ _ _ (Nat.zero_add _) (fun _ h => (Nat.not_lt_zero _ h).elim)

/-- The counter and the value on a tape where every attempted pair fails. -/
theorem run_timeout (hq : 0 < q) (a : ℚ) (x : Tape b)
    (hf : ∀ j, attemptAt p q a x j = none) :
    run p q a x = (attempts p, nearest a) := by
  rcases stopped hq p a x with ⟨j, _, hj, _⟩ | ⟨_, he⟩
  · rw [hf] at hj
    contradiction
  · exact he

/-- The first success fixes the count and integer independently of the tail. -/
theorem run_success (hq : 0 < q) (a : ℚ) (x : Tape b) (j : Fin (attempts p)) (k : ℤ)
    (hf : ∀ l, l < j → attemptAt p q a x l = none) (hk : attemptAt p q a x j = some k) :
    run p q a x = (j.val + 1, k) := by
  rcases stopped hq p a x with ⟨l, hp, hl, he⟩ | ⟨hall, _⟩
  · rcases lt_trichotomy l j with h | rfl | h
    · rw [hf _ h] at hl
      contradiction
    · exact Prod.ext he (Option.some.inj (hl.symm.trans hk))
    · rw [hp _ h] at hk
      contradiction
  · rw [hall] at hk
    contradiction

#print axioms run_pair
#print axioms testWords
#print axioms accepted_iff
#print axioms rejected_iff
#print axioms attempt_mode_at
#print axioms attempt_window
#print axioms scanWords
#print axioms scan_params
#print axioms value_eq
#print axioms run_eq_scan
#print axioms Stopped
#print axioms scan_stopped
#print axioms stopped
#print axioms run_success
#print axioms run_timeout

end CVPRelease.IntegerReverse
