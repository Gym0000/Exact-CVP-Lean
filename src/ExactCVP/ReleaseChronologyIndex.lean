import ExactCVP.ReleaseChronologyBase

/-!
# Scattering the result of a grouping pass

A counting or radix pass may give one nonempty run of IDs per key.
Use its first ID as the address and scatter that address back to every
member. Neither the order of runs nor the order inside them matters here.
The transitions still read the original, unpermuted event vector.
-/

namespace CVPRelease.Chronology

variable {u : ℕ} {κ : Type*}

/-- A nonempty run in the grouped index. -/
structure Block (u : ℕ) where
  first : Fin u
  rest : List (Fin u)

def Block.ids (g : Block u) : List (Fin u) := g.first :: g.rest

/-- A precise interface for an external grouping pass. Only the list of
IDs is regrouped. This permutation is never applied to the event stream. -/
structure Grouped (key : Fin u → κ) (gs : List (Block u)) : Prop where
  cover : (gs.flatMap Block.ids).Perm (List.finRange u)
  uniform : ∀ g ∈ gs, ∀ i ∈ g.ids, key i = key g.first
  separate : ∀ g ∈ gs, ∀ h ∈ gs, key g.first = key h.first → g.first = h.first

/-- One assignment per ID, with no comparisons on keys. -/
def mark (v : Fin u) (ids : List (Fin u)) (s : Fin u → Fin u) : Fin u → Fin u :=
  ids.foldl (fun t i => Function.update t i v) s

def scatterRows : List (Block u) → (Fin u → Fin u)
  | [] => id
  | g :: gs => mark g.first g.ids (scatterRows gs)

def scatter (gs : List (Block u)) : Layout u :=
  let s := scatterRows gs
  ⟨fun i => (s i).val, fun i => (s i).isLt⟩

theorem mark_apply (v : Fin u) (ids : List (Fin u)) (s : Fin u → Fin u) (i : Fin u) :
    mark v ids s i = if i ∈ ids then v else s i := by
  unfold mark
  induction ids generalizing s with
  | nil => simp
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp [ih]
    · simp [ih, h]

/-- Every assigned address is the representative of a block containing
that very occurrence. No equality or sorting assumption is used here. -/
theorem scatter_source (gs : List (Block u)) (i : Fin u) (hi : i ∈ gs.flatMap Block.ids) :
    ∃ g ∈ gs, i ∈ g.ids ∧ scatterRows gs i = g.first := by
  induction gs with
  | nil => simp at hi
  | cons g gs ih =>
    rw [scatterRows, mark_apply]
    by_cases h : i ∈ g.ids
    · exact ⟨g, List.mem_cons_self, h, ite_eq_left h⟩
    · rw [List.flatMap_cons, List.mem_append] at hi
      obtain ⟨b, hb, hm, he⟩ := ih (hi.resolve_left h)
      exact ⟨b, List.mem_cons_of_mem _ hb, hm, (ite_eq_right h).trans he⟩

theorem Grouped.exact {key : Fin u → κ} {gs : List (Block u)} (h : Grouped key gs) :
    (scatter gs).Exact key := by
  have src (i : Fin u) := scatter_source gs i (h.cover.mem_iff.mpr (List.mem_finRange i))
  intro i j
  obtain ⟨g, hg, hi, ei⟩ := src i
  obtain ⟨b, hb, hj, ej⟩ := src j
  change (scatterRows gs i).val = (scatterRows gs j).val ↔ _
  rw [← Fin.ext_iff, ei, ej, h.uniform g hg i hi, h.uniform b hb j hj]
  exact ⟨congrArg key, h.separate g hg b hb⟩

/-- The inner folds perform one write per occurrence, including duplicates. -/
theorem Grouped.writes {key : Fin u → κ} {gs : List (Block u)} (h : Grouped key gs) :
    (gs.map (fun g => g.ids.length)).sum = u := by
  have e := h.cover.length_eq
  rw [List.length_flatMap, List.length_finRange] at e
  exact e

abbrev Grouper (κ : Type*) := {n : ℕ} → (Fin n → κ) → List (Block n)

def fromGroups (groups : Grouper κ) : Indexer κ :=
  fun key => scatter (groups key)

theorem fromGroups_correct (groups : Grouper κ)
    (h : ∀ {n : ℕ} (key : Fin n → κ), Grouped key (groups key)) :
    Correct (fromGroups groups) :=
  fun key => (h key).exact

end CVPRelease.Chronology
