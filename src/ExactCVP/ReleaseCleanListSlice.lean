import ExactCVP.ReleaseCleanListCorrection

/-!
# One stable parity slice

Each occurrence carries its original zero-based ID. In a right-to-left
scan, equality must replace the incumbent minimum. The last ID, in
contrast, is fixed as soon as a slice is opened.
-/

namespace CVPRelease.CleanList

open Spec CVP CVPBase.Distance CVPBase.Selection

variable {p n : ℕ}

/-- A row together with its position in the stream of surviving rows. -/
abbrev Row (n : ℕ) := Coeff n × ℕ

def tag (x : Row n) : Coeff n := NearTable.parity x.1

/-- Compare entire parity vectors, including the empty vector. -/
def matchesKey (k : Coeff n) (x : Row n) : Bool :=
  decide (List.ofFn (tag x) = List.ofFn k)

@[simp] theorem matchesKey_iff (k : Coeff n) (x : Row n) :
    matchesKey k x = true ↔ tag x = k := by
  rw [matchesKey, decide_eq_true_eq, List.ofFn_inj]

def slice (k : Coeff n) (xs : List (Row n)) := xs.filter (matchesKey k)

theorem slice_cons (k : Coeff n) (x : Row n) (xs : List (Row n)) :
    slice k (x :: xs) = if tag x = k then x :: slice k xs else slice k xs := by
  simp only [slice, List.filter_cons, matchesKey_iff]

theorem mem_slice {k : Coeff n} {x : Row n} {xs : List (Row n)} :
    x ∈ slice k xs ↔ x ∈ xs ∧ tag x = k := by
  rw [slice, List.mem_filter, matchesKey_iff]

theorem slice_empty {k : Coeff n} {xs : List (Row n)} :
    slice k xs = [] ↔ k ∉ xs.map tag := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_slice, List.mem_map, not_exists,
    not_and]

theorem slice_rows (k : Coeff n) (xs : List (Row n)) :
    (slice k xs).map Prod.fst = NearTable.inBucket (xs.map Prod.fst) k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases he : NearTable.parity x.1 = k <;>
      simp only [slice_cons, tag, List.map_cons, ih, NearTable.inBucket, List.filter_cons,
        decide_eq_true_eq, he, ↓reduceIte]

/-- The two IDs may differ. Cache the minimum so that each row need be
scored just once during the scan. -/
structure Slot (n : ℕ) where
  last : Row n
  winner : Row n
  value : ℚ

variable (A : Basis p n) (t : Fin p → ℚ)

def single (x : Row n) : Slot n := ⟨x, x, Tiny.score A t x.1⟩

/-- Prepend one earlier occurrence to an already open slice. -/
def extend (x : Row n) (s : Slot n) : Slot n :=
  let r := Tiny.score A t x.1
  if r ≤ s.value then ⟨s.last, x, r⟩ else s

theorem extend_last (x : Row n) (s : Slot n) :
    (extend A t x s).last = s.last := by
  unfold extend
  dsimp only
  split <;> rfl

/-- A single pass over a slice, with no dummy row for an empty slice. -/
def summarize : List (Row n) → Option (Slot n)
  | [] => none
  | x :: xs =>
    match summarize xs with
    | none => some (single A t x)
    | some s => some (extend A t x s)

theorem summarize_last (xs : List (Row n)) :
    (summarize A t xs).map Slot.last = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [summarize, List.getLast?_cons, ← ih]
    cases summarize A t xs with
    | none => rfl
    | some s => exact congrArg some (extend_last A t x s)

theorem summarize_none (xs : List (Row n)) : summarize A t xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [summarize]
  | cons x xs => rw [summarize]; cases summarize A t xs <;> simp

/-- Specify the occurrence, including its ID. Every equal minimum lies
at or after this position even if two rows have identical coefficients. -/
def First (xs : List (Row n)) (x : Row n) : Prop :=
  ∃ i : ℕ, xs[i]? = some x ∧ ∀ (j : ℕ) (y : Row n), xs[j]? = some y →
    squared A t x.1 ≤ squared A t y.1 ∧ (squared A t x.1 = squared A t y.1 → i ≤ j)

theorem summarize_first {xs : List (Row n)} {s : Slot n} (h : summarize A t xs = some s) :
    s.value = squared A t s.winner.1 ∧ First A t xs s.winner := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    rw [summarize] at h
    cases he : summarize A t xs with
    | none =>
      rw [he] at h
      obtain rfl := Option.some.inj h
      rw [(summarize_none A t xs).mp he]
      refine ⟨Tiny.score_eq A t _, 0, rfl, ?_⟩
      rintro (_ | j) y hy
      · obtain rfl := Option.some.inj hy
        exact ⟨le_rfl, fun _ => le_rfl⟩
      · simp at hy
    | some b =>
      rw [he] at h
      obtain rfl := Option.some.inj h
      obtain ⟨hv, i, hi, best⟩ := ih he
      rw [extend, Tiny.score_eq, hv]
      split
      · next le =>
        refine ⟨rfl, 0, rfl, ?_⟩
        rintro (_ | j) y hy
        · obtain rfl := Option.some.inj hy
          exact ⟨le_rfl, fun _ => le_rfl⟩
        · exact ⟨le.trans (best j y hy).1, fun _ => Nat.zero_le _⟩
      · next lt =>
        refine ⟨hv, i + 1, hi, ?_⟩
        rintro (_ | j) y hy
        · obtain rfl := Option.some.inj hy
          exact ⟨(lt_of_not_ge lt).le, fun eq => False.elim (lt eq.ge)⟩
        · exact ⟨(best j y hy).1, fun eq => Nat.succ_le_succ ((best j y hy).2 eq)⟩

/-- Dropping IDs after a stable minimum scan gives the very same occurrence
as the rational candidate selector. -/
theorem summarize_pick (xs : List (Row n)) :
    (summarize A t xs).map (fun s => s.winner.1) = Tiny.pick A t (xs.map Prod.fst) := by
  cases h : summarize A t xs with
  | none =>
    rw [(summarize_none A t _).mp h]
    rfl
  | some s =>
    obtain ⟨i, hi, best⟩ := (summarize_first A t h).2
    have atPos : (xs.map Prod.fst)[i]? = some s.winner.1 := by
      rw [List.getElem?_map, hi]
      rfl
    have first : FirstAt (squared A t) (xs.map Prod.fst) i := by
      refine ⟨_, atPos, fun j y hy => ?_⟩
      rw [List.getElem?_map] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact best j z hz
    cases eq : xs.map Prod.fst with
    | nil => rw [eq] at atPos; simp at atPos
    | cons a as' =>
      rw [eq] at atPos first
      have pos : i = Candidates.position A t a as' :=
        first.unique ⟨_, Candidates.best_spec A t a as'⟩
      rw [pos] at atPos
      rw [Tiny.pick_cons]
      exact atPos.symm.trans (Candidates.best_spec A t a as').1

theorem summarize_bucket (xs : List (Row n)) (k : Coeff n) :
    (summarize A t (slice k xs)).map (fun s => s.winner.1) =
      NearTable.bucketWinner A t (xs.map Prod.fst) k := by
  rw [summarize_pick, slice_rows, NearTable.bucketWinner]
  cases NearTable.inBucket (xs.map Prod.fst) k with
  | nil => rfl
  | cons x ys => exact Tiny.pick_cons A t x ys

#print axioms tag
#print axioms matchesKey
#print axioms slice
#print axioms single
#print axioms extend
#print axioms summarize
#print axioms matchesKey_iff
#print axioms slice_cons
#print axioms mem_slice
#print axioms slice_empty
#print axioms slice_rows
#print axioms extend_last
#print axioms summarize_last
#print axioms summarize_none
#print axioms summarize_first
#print axioms summarize_pick
#print axioms summarize_bucket

end CVPRelease.CleanList
