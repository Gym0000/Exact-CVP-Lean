import ExactCVP.ReleaseOriginalHit
import ExactCVP.ReleaseProjected

/-!
# Finite records and selection by observed score

Each input list is one routed tree's batch. Processing a history preserves tree
boundaries until after each capped output has been decoded. The executable
selection returns a duplicate-free list. Its finite-set interpretation simply
forgets order, with no further comparison or choice of representatives.
-/

namespace CVPRelease.Cover

open CVP.PairStream CVP.IntegerAveraging

variable {N n : ℕ} {α S : Type*}

/-- A single tree's finite input, including the actual route of every mark. -/
abbrev Batch (N n : ℕ) := List (Record N (Vec n))

/-- Decode every emitted coefficient, preserving repetitions within this run. -/
def points (output : Batch N n → List (Vec n)) (decode : Vec n → α)
    (xs : Batch N n) : List α :=
  (output xs).map decode

/-- Concatenate the observations from separately executed trees. -/
def collect (one : Batch N n → List α) (history : List (Batch N n)) : List α :=
  history.flatMap one

/-- The score of a least observed point, if there is any observation. -/
def observedMin [Min S] (score : α → S) (xs : List α) : Option S :=
  (xs.map score).min?

/-- The final pass compares points for equality, independently of their scores. -/
def distinct [DecidableEq α] (xs : List α) : {ys : List α // ys.Nodup} :=
  ⟨xs.dedup, List.nodup_dedup xs⟩

/-- Use a closed cutoff relative to the observed minimum. Missing observations
give an empty result without a sentinel score. -/
def select [DecidableEq α] [Min S] [LE S] [DecidableLE S] [Add S]
    (score : α → S) (δ : S) (xs : List α) : {ys : List α // ys.Nodup} :=
  match observedMin score xs with
  | none => distinct []
  | some a => distinct (xs.filter fun x => decide (score x ≤ a + δ))

/-- Reference algorithm on the raw batches. The one-batch function is applied
independently at each boundary. No witness of a hit is an input. -/
def postprocess [DecidableEq α] [Min S] [LE S] [DecidableLE S] [Add S]
    (one : Batch N n → List α) (score : α → S) (δ : S)
    (history : List (Batch N n)) : {ys : List α // ys.Nodup} :=
  select score δ (collect one history)

/-- View the already duplicate-free representation as a finite set. -/
def asFinset (ys : {l : List α // l.Nodup}) : Finset α := ⟨ys.val, ys.property⟩

@[simp] theorem mem_asFinset (ys : {l : List α // l.Nodup}) (x : α) :
    x ∈ asFinset ys ↔ x ∈ ys.val := Iff.rfl

theorem mem_collect {one : Batch N n → List α} {history : List (Batch N n)} {x : α} :
    x ∈ collect one history ↔ ∃ xs ∈ history, x ∈ one xs :=
  List.mem_flatMap

section Selection

variable [DecidableEq α] [LinearOrder S] [Add S] (score : α → S) (δ : S)
    (xs : List α) (x : α)

@[simp] theorem select_nil : (select score δ []).val = [] := rfl

@[simp] theorem postprocess_nil (one : Batch N n → List α) :
    (postprocess one score δ []).val = [] := rfl

/-- Membership on an arbitrary input, even if all globally optimal points
are missing. The minimum is attained by an entry of this very list. -/
theorem mem_select :
    x ∈ (select score δ xs).val ↔
      x ∈ xs ∧ ∃ a, observedMin score xs = some a ∧ score x ≤ a + δ := by
  unfold select
  cases observedMin score xs <;> simp [distinct]

omit [DecidableEq α] [Add S] in
theorem observedMin_eq_some {a : S} :
    observedMin score xs = some a ↔
      (∃ y ∈ xs, score y = a) ∧ ∀ y ∈ xs, a ≤ score y := by
  rw [observedMin, List.min?_eq_some_iff, List.mem_map]
  constructor
  · exact fun h => ⟨h.1, fun y hy => h.2 _ (List.mem_map_of_mem hy)⟩
  · refine fun h => ⟨h.1, ?_⟩
    intro b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact h.2 y hy

/-- Equal scores receive the same decision on observed points, even when
the points also share every parity digit. -/
theorem retain_tie {y : α} (hx : x ∈ (select score δ xs).val)
    (hy : y ∈ xs) (he : score y = score x) : y ∈ (select score δ xs).val := by
  rw [mem_select] at hx ⊢
  rw [he]
  exact ⟨hy, hx.2⟩

theorem mem_of_observedMin {a : S} (h : observedMin score xs = some a) :
    x ∈ (select score δ xs).val ↔ x ∈ xs ∧ score x ≤ a + δ := by
  simp only [mem_select, h, Option.some.injEq, exists_eq_left']

end Selection

end CVPRelease.Cover
