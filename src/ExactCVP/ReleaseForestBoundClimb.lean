import ExactCVP.ReleaseForestBoundState

/-!
# Following a record through the middle slots and into the root

A visit names the arguments of an actual recursive call to `PairStream.climb`.
It need not end in an emission. This matters when a match one level down
produces a value which waits, or is discarded, at the next level.
-/

namespace CVPRelease.ForestBound

open CVP CVP.IntegerAveraging CVP.PairStream

variable {N n W : ℕ} {R : Rules (Vec n) (Vec n)}
    {key : ℕ → Vec n → Vec n} {r : Digit N} {ds : List (Digit N)}
    {x : Vec n} {s : Middle N (Vec n) (Vec n)}

/-- The first call, followed only by the recursive branch on the head match.
The level is determined separately at each remaining route. -/
inductive Visit (R : Rules (Vec n) (Vec n)) (r : Digit N) (ds : List (Digit N))
    (x : Vec n) (s : Middle N (Vec n) (Vec n)) :
    List (Digit N) → Vec n → Middle N (Vec n) (Vec n) → Prop
  | start : Visit R r ds x s ds x s
  | next {d tail z t k a b es}
      (here : Visit R r ds x s (d :: tail) z t)
      (matchHead : (keyed middleStep t (enter R r d tail z)).2 = (k, a, b) :: es) :
      Visit R r ds x s tail (R.combine (tail.length + 1) a b)
        (keyed middleStep t (enter R r d tail z)).1

/-- The terminal dictionaries and arrival of the original climb agree with
those of the continuation at any such visit. -/
theorem Visit.climb_eq {path z t} (h : Visit R r ds x s path z t) :
    climb R r ds x s = climb R r path z t := by
  induction h with
  | start => rfl
  | next _ he ih =>
    unfold enter at he
    rw [ih, climb]
    simp only [he, enter]

/-- The value in flight and the entire live dictionary at every visited level. -/
theorem visit_fits (hs : MiddleFits W s) (hx : Fits W x)
    {path z t} (h : Visit (IntegerTree.rules key) r ds x s path z t) :
    Fits W z ∧ MiddleFits W t := by
  induction h with
  | start => exact ⟨hx, hs⟩
  | @next d tail z t k a b es _ he ih =>
    have hm := keyed_middle (p := enter (IntegerTree.rules key) r d tail z)
      ih.2 (sideFits d.2 ih.1)
    have edge := hm.2 (k, a, b) (by rw [he]; exact List.mem_cons_self)
    exact ⟨edge.average, hm.1⟩

/-- Bounds at the end and throughout one climb. -/
structure ClimbFits (W : ℕ) (R : Rules (Vec n) (Vec n)) (r : Digit N)
    (ds : List (Digit N)) (x : Vec n) (s : Middle N (Vec n) (Vec n)) : Prop where
  slots : MiddleFits W (climb R r ds x s).1
  arrival : ∀ v, (climb R r ds x s).2 = some v → SideFits W v.2
  visits : ∀ {path z t}, Visit R r ds x s path z t → Fits W z ∧ MiddleFits W t

/-- In particular the sum and average are bounded at every middle match,
even if no value from this record ever reaches the root. -/
theorem ClimbFits.middle (h : ClimbFits W R r ds x s) {d tail z t}
    (v : Visit R r ds x s (d :: tail) z t) :
    let p := keyed middleStep t (enter R r d tail z)
    MiddleFits W p.1 ∧ ∀ e ∈ p.2, PairFits W e.2.1 e.2.2 :=
  keyed_middle (p := enter R r d tail z) (h.visits v).2 (sideFits d.2 (h.visits v).1)

/-- The same visit can be extended directly with the head match observed
by the Boolean dictionary in `Front.ascend`. -/
theorem Visit.next_store {d tail z t k a b es} (v : Visit R r ds x s (d :: tail) z t)
    (he : (Front.store Front.sameMid Front.slotStep t (enter R r d tail z)).2 =
      (k, a, b) :: es) :
    Visit R r ds x s tail (R.combine (tail.length + 1) a b)
      (Front.store Front.sameMid Front.slotStep t (enter R r d tail z)).1 := by
  rw [Front.store_eq Front.sameMid_iff, Front.slotStep_eq] at he ⊢
  exact v.next he

theorem ClimbFits.store (h : ClimbFits W R r ds x s) {d tail z t}
    (v : Visit R r ds x s (d :: tail) z t) :
    let p := Front.store Front.sameMid Front.slotStep t (enter R r d tail z)
    MiddleFits W p.1 ∧ ∀ e ∈ p.2, PairFits W e.2.1 e.2.2 := by
  rw [Front.store_eq Front.sameMid_iff, Front.slotStep_eq]
  exact h.middle v

theorem climb_fits (key : ℕ → Vec n → Vec n) (r : Digit N) (ds : List (Digit N))
    (hs : MiddleFits W s) (hx : Fits W x) :
    ClimbFits W (IntegerTree.rules key) r ds x s := by
  induction ds generalizing x s with
  | nil =>
    refine ⟨hs, ?_, visit_fits hs hx⟩
    intro v hv
    rw [climb, Option.some.injEq] at hv
    subst v
    exact sideFits r.2 hx
  | cons d ds ih =>
    have hm := keyed_middle (p := enter (IntegerTree.rules key) r d ds x)
      hs (sideFits d.2 hx)
    have stop : MiddleFits W (climb (IntegerTree.rules key) r (d :: ds) x s).1 ∧
        ∀ v, (climb (IntegerTree.rules key) r (d :: ds) x s).2 = some v → SideFits W v.2 := by
      unfold enter at hm
      rw [climb]
      split
      · exact ⟨hm.1, fun _ h => nomatch h⟩
      · rename_i k a b es he
        have edge := hm.2 (k, a, b) (by rw [he]; exact List.mem_cons_self)
        have rest := ih hm.1 edge.average
        exact ⟨rest.slots, rest.arrival⟩
    exact ⟨stop.1, stop.2, visit_fits hs hx⟩

variable {tree : Tree N (Vec n) (Vec n)} {a : Record N (Vec n)}

/-- Information available to a consumer of a single clipped burst. -/
structure StepFits (W : ℕ) (R : Rules (Vec n) (Vec n)) (tree : Tree N (Vec n) (Vec n))
    (a : Record N (Vec n)) (p : Tree N (Vec n) (Vec n) × List (Edge N (Vec n) (Vec n))) :
    Prop where
  climb : ClimbFits W R a.rootDigit a.inner a.value tree.slots
  live : Live W p.1
  edges : ∀ e ∈ p.2, PairFits W e.2.1 e.2.2

theorem push_fits (key : ℕ → Vec n → Vec n) {limit : List (Vec n) → List (Vec n)}
    (sub : ∀ xs, limit xs ⊆ xs) (hs : Live W tree) (ha : Fits W a.value) :
    StepFits W (IntegerTree.rules key) tree a (push (IntegerTree.rules key) limit tree a) := by
  have h := climb_fits key a.rootDigit a.inner hs.slots ha
  rw [push]
  split
  · exact ⟨h, ⟨h.slots, hs.buckets⟩, fun _ he => False.elim (List.not_mem_nil he)⟩
  · rename_i v hv
    have hb := keyed_root (p := v) sub hs.buckets (h.arrival v hv)
    exact ⟨h, ⟨h.slots, hb.1⟩, hb.2⟩

theorem push_take_fits (key : ℕ → Vec n → Vec n) (C : ℕ)
    (hs : Live W tree) (ha : Fits W a.value) :
    StepFits W (IntegerTree.rules key) tree a
      (push (IntegerTree.rules key) (List.take C) tree a) :=
  push_fits key (fun _ => (List.take_prefix ..).subset) hs ha

/-- The executable Boolean-key comparison has the same full step invariant. -/
theorem advance_fits (key : ℕ → Vec n → Vec n) (C : ℕ)
    (hs : Live W tree) (ha : Fits W a.value) :
    StepFits W (IntegerTree.rules key) tree a
      (Front.advance (IntegerTree.rules key) (List.take C) tree a) := by
  rw [Front.advance_eq]
  exact push_take_fits key C hs ha

/-- A pointwise bound on occurrences, with no prescribed route length. -/
def BatchFits (W : ℕ) (xs : Cover.Batch N n) : Prop := ∀ a ∈ xs, Fits W a.value

theorem BatchFits.take {xs : Cover.Batch N n} (h : BatchFits W xs) (i : ℕ) :
    BatchFits W (xs.take i) :=
  fun a ha => h a ((List.take_prefix ..).subset ha)

/-- Whole dictionaries after any prefix, with arbitrary bounded initial data.
The identity limiter and every constant burst cutoff are special cases. -/
theorem run_fits (key : ℕ → Vec n → Vec n) {limit : List (Vec n) → List (Vec n)}
    (sub : ∀ ys, limit ys ⊆ ys) (hs : Live W tree) {xs : Cover.Batch N n}
    (hx : BatchFits W xs) :
    let p := run (push (IntegerTree.rules key) limit) tree xs
    Live W p.1 ∧ ∀ e ∈ p.2, PairFits W e.2.1 e.2.2 := by
  induction xs generalizing tree with
  | nil => exact ⟨hs, fun _ he => False.elim (List.not_mem_nil he)⟩
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.forall_mem_cons.mp hx
    have h := push_fits key (a := a) sub hs ha
    have t := ih h.live hxs
    refine ⟨t.1, fun e he => ?_⟩
    exact (List.mem_append.mp he).elim (h.edges e) (t.2 e)

#print axioms Visit
#print axioms Visit.climb_eq
#print axioms visit_fits
#print axioms ClimbFits
#print axioms ClimbFits.middle
#print axioms Visit.next_store
#print axioms ClimbFits.store
#print axioms climb_fits
#print axioms StepFits
#print axioms push_fits
#print axioms push_take_fits
#print axioms advance_fits
#print axioms BatchFits
#print axioms BatchFits.take
#print axioms run_fits

end CVPRelease.ForestBound
