import CVP.PairStream
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Finite addresses and chronological occurrence identifiers

Addresses select cells, never the traversal order. The two indices of a hit
refer to positions in the original event vector, even for equal payloads.
The first field records the arrival responsible for the burst.
-/

namespace CVPRelease.Chronology

open CVP.PairStream

variable {u : ℕ} {κ α β σ τ : Type*}

/-- A finite array assignment, with no requirement on unused addresses. -/
structure Layout (u : ℕ) where
  home : Fin u → ℕ
  bounded : ∀ i, home i < u

def Layout.addr (a : Layout u) (i : Fin u) : Fin u := ⟨a.home i, a.bounded i⟩

/-- The entire key contract on the supplied vector of occurrences. -/
def Layout.Exact (a : Layout u) (key : Fin u → κ) : Prop :=
  ∀ i j, a.home i = a.home j ↔ key i = key j

theorem Layout.Exact.addr_eq {a : Layout u} {key : Fin u → κ} (h : a.Exact key)
    (i j : Fin u) : a.addr i = a.addr j ↔ key i = key j :=
  Fin.ext_iff.trans (h i j)

/-- A different assignment can be computed for each vector, including the empty one. -/
abbrev Indexer (κ : Type*) := {n : ℕ} → (Fin n → κ) → Layout n

def Correct (index : Indexer κ) : Prop :=
  ∀ {n : ℕ} (key : Fin n → κ), (index key).Exact key

section Witness

variable [DecidableEq κ]

/-- An executable witness of feasibility. Its search cost is separate from
the visits of an indexed pass. A counting or radix index can replace it. -/
def representative (key : Fin u → κ) (i : Fin u) : Fin u :=
  ((List.finRange u).find? (fun j => decide (key j = key i))).getD i

def byFirst : Indexer κ := fun key =>
  ⟨fun i => (representative key i).val, fun i => (representative key i).isLt⟩

theorem find_representative (key : Fin u → κ) (i : Fin u) :
    (List.finRange u).find? (fun j => decide (key j = key i)) =
      some (representative key i) := by
  unfold representative
  cases h : (List.finRange u).find? (fun j => decide (key j = key i)) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp h i (List.mem_finRange i))
  | some j => rfl

theorem byFirst_correct : Correct (byFirst (κ := κ)) := by
  intro n key i j
  change (representative key i).val = (representative key j).val ↔ _
  rw [← Fin.ext_iff]
  constructor
  · intro h
    have hi : key (representative key i) = key i := by
      simpa using List.find?_some (find_representative key i)
    have hj : key (representative key j) = key j := by
      simpa using List.find?_some (find_representative key j)
    exact hi.symm.trans ((congrArg key h).trans hj)
  · intro h
    apply Option.some.inj
    rw [← find_representative, ← find_representative, h]

end Witness

/-- A burst element is the trigger ID followed by the oriented pair of IDs. -/
abbrev Hit (u : ℕ) := Fin u × Fin u × Fin u

def decode (key : Fin u → κ) (value : Fin u → α) (p : Hit u) : κ × α × α :=
  (key p.1, value p.2.1, value p.2.2)

def event (key : Fin u → κ) (side : Fin u → Bool) (value : Fin u → α)
    (i : Fin u) : κ × (α ⊕ α) :=
  (key i, onSide (side i) (value i))

abbrev Events (κ α : Type*) := List (κ × (α ⊕ α))

/-- The three views of one event vector share an array in the evaluator. -/
structure Columns (u : ℕ) (κ α : Type*) where
  key : Fin u → κ
  side : Fin u → Bool
  value : Fin u → α

def columns (xs : Events κ α) : Columns xs.length κ α :=
  let data := xs.toArray
  ⟨fun i => (data[i.val]'i.isLt).1,
   fun i => match (data[i.val]'i.isLt).2 with
     | .inl _ => false
     | .inr _ => true,
   fun i => Sum.elim id id (data[i.val]'i.isLt).2⟩

def keys (xs : Events κ α) := (columns xs).key

def sides (xs : Events κ α) := (columns xs).side

def values (xs : Events κ α) := (columns xs).value

/-- Retag payloads with their original positions. -/
def numbered (xs : Events κ α) : Events κ (Fin xs.length) :=
  (List.finRange xs.length).map (event (keys xs) (sides xs) id)

theorem events_eq (xs : Events κ α) :
    (List.finRange xs.length).map (event (keys xs) (sides xs) (values xs)) = xs := by
  have h : event (keys xs) (sides xs) (values xs) = xs.get := by
    funext i
    change ((xs.get i).1, onSide (match (xs.get i).2 with
      | .inl _ => false
      | .inr _ => true) (Sum.elim id id (xs.get i).2)) = xs.get i
    cases xs.get i with
    | mk k v => cases v <;> rfl
  rw [h, ← List.ofFn_eq_map, List.ofFn_get]

/-- Counts come from the recursive transitions. A partner visit is one
read of an earlier root ID. `events` counts cells processed at this level. -/
structure Report (β : Type*) where
  out : List β
  events : ℕ
  partners : ℕ

def Report.zero : Report β := ⟨[], 0, 0⟩

def Report.step (burst : List β) (reads : ℕ) (rest : Report β) : Report β :=
  ⟨burst ++ rest.out, 1 + rest.events, reads + rest.partners⟩

def Report.map (f : α → β) (r : Report α) : Report β :=
  ⟨r.out.map f, r.events, r.partners⟩

/-- Relation only at addressed cells. Different events can name the same cell. -/
def Mirrors (a : Layout u) (key : Fin u → κ) (view : σ → τ)
    (s : Fin u → σ) (t : κ → τ) : Prop :=
  ∀ i, view (s (a.addr i)) = t (key i)

theorem Mirrors.write [DecidableEq κ] {a : Layout u} {key : Fin u → κ}
    {view : σ → τ} {s : Fin u → σ} {t : κ → τ}
    (h : Mirrors a key view s t) (ha : a.Exact key) (i : Fin u)
    {x : σ} {y : τ} (hx : view x = y) :
    Mirrors a key view (Function.update s (a.addr i) x) (Function.update t (key i) y) := by
  intro j
  by_cases e : key j = key i
  · rw [(ha.addr_eq j i).mpr e, e, Function.update_self, Function.update_self, hx]
  · rw [Function.update_of_ne (mt (ha.addr_eq j i).mp e), Function.update_of_ne e, h j]

end CVPRelease.Chronology
