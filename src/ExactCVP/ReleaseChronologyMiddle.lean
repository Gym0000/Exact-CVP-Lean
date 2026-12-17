import ExactCVP.ReleaseChronologyBase

/-!
# One middle pass

The table keeps both first IDs even after a match. Only a write into an
empty side can emit. The loop visits the input vector from left to right.
-/

namespace CVPRelease.Chronology

open CVP.PairStream

variable {u : ℕ} {κ α : Type*}

/-- The first occurrence on each side, if seen. -/
structure First (u : ℕ) where
  left : Option (Fin u)
  right : Option (Fin u)

def First.blank : First u := ⟨none, none⟩

def First.arrive (c : First u) (right : Bool) (i : Fin u) : First u × List (Hit u) :=
  match right, c.left, c.right with
  | false, none, r => (⟨some i, r⟩, r.toList.map fun j => (i, i, j))
  | true, l, none => (⟨l, some i⟩, l.toList.map fun j => (i, j, i))
  | false, some _, _ => (c, [])
  | true, _, some _ => (c, [])

/-- One addressed read and write at the incoming ID. -/
def midStep (a : Layout u) (side : Fin u → Bool) (s : Fin u → First u) (i : Fin u) :
    (Fin u → First u) × List (Hit u) :=
  let p := (s (a.addr i)).arrive (side i) i
  (Function.update s (a.addr i) p.1, p.2)

def midScan (a : Layout u) (side : Fin u → Bool) :
    (Fin u → First u) → List (Fin u) → Report (Hit u)
  | _, [] => .zero
  | s, i :: is =>
    let p := midStep a side s i
    .step p.2 0 (midScan a side p.1 is)

def middlePass (a : Layout u) (side : Fin u → Bool) : Report (Hit u) :=
  midScan a side (fun _ => .blank) (List.finRange u)

/-- Forgetting the two IDs in a completed cell recovers the online slot. -/
def First.view (value : Fin u → α) (c : First u) : Slot α :=
  match c.left, c.right with
  | none, none => .vacant
  | some i, none => .waitingLeft (value i)
  | none, some j => .waitingRight (value j)
  | some _, some _ => .closed

theorem First.arrive_sim (key : Fin u → κ) (value : Fin u → α) (c : First u)
    (right : Bool) (i : Fin u) :
    let p := c.arrive right i
    let q := middleStep (c.view value) (onSide right (value i))
    p.1.view value = q.1 ∧ p.2.map (decode key value) = q.2.map (Prod.mk (key i)) := by
  obtain ⟨l, r⟩ := c
  cases right <;> cases l <;> cases r <;> exact ⟨rfl, rfl⟩

theorem First.burst (c : First u) (right : Bool) (i : Fin u) :
    (c.arrive right i).2.length ≤ 1 ∧ ∀ p ∈ (c.arrive right i).2, p.1 = i := by
  obtain ⟨l, r⟩ := c
  cases right <;> cases l <;> cases r <;> simp [arrive, Option.toList]

/-- The local simulation includes state synchronization for the next arrival. -/
theorem midStep_sim [DecidableEq κ] {a : Layout u} {key : Fin u → κ}
    (ha : a.Exact key) (side : Fin u → Bool) (value : Fin u → α)
    {s : Fin u → First u} {t : κ → Slot α}
    (h : Mirrors a key (First.view value) s t) (i : Fin u) :
    let p := midStep a side s i
    let q := keyed middleStep t (event key side value i)
    Mirrors a key (First.view value) p.1 q.1 ∧ p.2.map (decode key value) = q.2 := by
  have e := First.arrive_sim key value (s (a.addr i)) (side i) i
  simp only [midStep, keyed, event, ← h i]
  exact ⟨h.write ha i e.1, e.2⟩

theorem midScan_exact [DecidableEq κ] {a : Layout u} {key : Fin u → κ}
    (ha : a.Exact key) (side : Fin u → Bool) (value : Fin u → α)
    (is : List (Fin u)) {s : Fin u → First u} {t : κ → Slot α}
    (h : Mirrors a key (First.view value) s t) :
    (midScan a side s is).out.map (decode key value) =
      (run (keyed middleStep) t (is.map (event key side value))).2 := by
  induction is generalizing s t with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hs, ho⟩ := midStep_sim ha side value h i
    simp only [midScan, Report.step, List.map_append, List.map_cons, run, ho, ih hs]

/-- The payload function is arbitrary. In particular it can be the identity
on IDs, before doing any lossy decoding of repeated payload values. -/
theorem middlePass_exact [DecidableEq κ] {a : Layout u} {key : Fin u → κ}
    (ha : a.Exact key) (side : Fin u → Bool) (value : Fin u → α) :
    (middlePass a side).out.map (decode key value) =
      (run (keyed middleStep) (fun _ => .vacant)
        ((List.finRange u).map (event key side value))).2 :=
  midScan_exact ha side value _ (fun _ => rfl)

theorem middle_ids [DecidableEq κ] (xs : Events κ α) (a : Layout xs.length)
    (ha : a.Exact (keys xs)) :
    (middlePass a (sides xs)).out.map (decode (keys xs) id) =
      (run (keyed middleStep) (fun _ => .vacant) (numbered xs)).2 :=
  middlePass_exact ha _ id

theorem middle_decoded [DecidableEq κ] (xs : Events κ α) (a : Layout xs.length)
    (ha : a.Exact (keys xs)) :
    (middlePass a (sides xs)).out.map (decode (keys xs) (values xs)) =
      (run (keyed middleStep) (fun _ => .vacant) xs).2 := by
  exact (middlePass_exact ha (sides xs) (values xs)).trans
    (congrArg (fun es => (run (keyed middleStep) (fun _ => .vacant) es).2) (events_eq xs))

theorem midScan_visits (a : Layout u) (side : Fin u → Bool)
    (s : Fin u → First u) (is : List (Fin u)) :
    let r := midScan a side s is
    r.events = is.length ∧ r.partners = 0 ∧ r.out.length ≤ is.length := by
  induction is generalizing s with
  | nil => exact ⟨rfl, rfl, le_rfl⟩
  | cons i is ih =>
    obtain ⟨he, hp, hl⟩ := ih (midStep a side s i).1
    have hb : (midStep a side s i).2.length ≤ 1 := (First.burst _ _ _).1
    simp only [midScan, Report.step, List.length_cons, List.length_append, he, hp]
    exact ⟨Nat.add_comm _ _, trivial, (Nat.add_le_add hb hl).trans_eq (Nat.add_comm _ _)⟩

/-- This count does not even require the assignment to be correct. -/
theorem middlePass_visits (a : Layout u) (side : Fin u → Bool) :
    let r := middlePass a side
    r.events = u ∧ r.partners = 0 ∧ r.out.length ≤ u := by
  simpa only [middlePass, List.length_finRange] using
    midScan_visits a side (fun _ => .blank) (List.finRange u)

end CVPRelease.Chronology
