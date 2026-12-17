import ExactCVP.ReleaseChronologyBase

/-!
# Capped chronological root pass

Each side is an append-only array. A burst starts at index zero on the
opposite side. The only operation that fetches an old ID first checks
both the remaining quota and the end of the array.
-/

namespace CVPRelease.Chronology

open CVP.PairStream

variable {u : ℕ} {κ α : Type*}

structure Burst (u : ℕ) where
  out : List (Hit u)
  reads : ℕ

/-- Visit up to the remaining quota, one partner at a time. The second
natural argument is the cursor into the earlier opposite occurrences. -/
def visit (row : Array (Fin u)) (make : Fin u → Hit u) : ℕ → ℕ → Burst u
  | 0, _ => ⟨[], 0⟩
  | b + 1, j =>
    if h : j < row.size then
      let p := make row[j]
      let tail := visit row make b (j + 1)
      ⟨p :: tail.out, 1 + tail.reads⟩
    else ⟨[], 0⟩

/-- Exact read trace of the bounded loop, also for a cursor at or past the end. -/
theorem visit_spec (row : Array (Fin u)) (make : Fin u → Hit u) (b j : ℕ) :
    visit row make b j =
      ⟨((row.toList.drop j).take b).map make, ((row.toList.drop j).take b).length⟩ := by
  induction b generalizing j with
  | zero => simp [visit]
  | succ b ih =>
    by_cases h : j < row.size
    · have hj : j < row.toList.length := by simpa using h
      rw [visit, dite_eq_left h, ih, List.drop_eq_getElem_cons hj]
      simp only [Array.getElem_toList, List.take_succ_cons, List.map_cons, List.length_cons,
        Nat.add_comm 1]
    · have hj : row.toList.length ≤ j := by simpa using Nat.le_of_not_lt h
      rw [visit, dite_eq_right h, List.drop_eq_nil_of_le hj]
      simp

/-- In the program, these arrays are extended only by push. -/
structure Rows (u : ℕ) where
  left : Array (Fin u)
  right : Array (Fin u)

def Rows.blank : Rows u := ⟨#[], #[]⟩

def Rows.arrive (r : Rows u) (right : Bool) (i : Fin u) (b : ℕ) : Rows u × Burst u :=
  match right with
  | false => (⟨r.left.push i, r.right⟩, visit r.right (fun j => (i, i, j)) b 0)
  | true => (⟨r.left, r.right.push i⟩, visit r.left (fun j => (i, j, i)) b 0)

def rootStep (a : Layout u) (side : Fin u → Bool) (s : Fin u → Rows u)
    (i : Fin u) (b : ℕ) : (Fin u → Rows u) × Burst u :=
  let p := (s (a.addr i)).arrive (side i) i b
  (Function.update s (a.addr i) p.1, p.2)

/-- Stop before the next event as soon as the quota is exhausted. -/
def rootScan (a : Layout u) (side : Fin u → Bool) :
    ℕ → (Fin u → Rows u) → List (Fin u) → Report (Hit u)
  | 0, _, _ => .zero
  | _ + 1, _, [] => .zero
  | b + 1, s, i :: is =>
    let p := rootStep a side s i (b + 1)
    .step p.2.out p.2.reads (rootScan a side (b + 1 - p.2.reads) p.1 is)

def rootPass (a : Layout u) (side : Fin u → Bool) (B : ℕ) : Report (Hit u) :=
  rootScan a side B (fun _ => .blank) (List.finRange u)

/-- This view is used only in the proof. The pass never maps the full rows. -/
def Rows.view (value : Fin u → α) (r : Rows u) : Bucket α :=
  ⟨r.left.toList.map value, r.right.toList.map value⟩

theorem Rows.arrive_sim (key : Fin u → κ) (value : Fin u → α) (r : Rows u)
    (right : Bool) (i : Fin u) (b : ℕ) :
    let p := r.arrive right i b
    let q := root id (r.view value) (onSide right (value i))
    p.1.view value = q.1 ∧
    p.2.out.map (decode key value) = (q.2.map (Prod.mk (key i))).take b ∧
    p.2.reads = min b (q.2.map (Prod.mk (key i))).length := by
  cases right <;> simp [arrive, visit_spec, view, onSide, root, CVP.PairStream.insert, decode,
    List.map_take, Function.comp_def]

theorem Rows.arrive_visits (r : Rows u) (right : Bool) (i : Fin u) (b : ℕ) :
    let p := (r.arrive right i b).2
    p.reads = p.out.length ∧ p.reads ≤ b := by
  cases right <;> simp [arrive, visit_spec]

theorem rootStep_sim [DecidableEq κ] {a : Layout u} {key : Fin u → κ}
    (ha : a.Exact key) (side : Fin u → Bool) (value : Fin u → α)
    {s : Fin u → Rows u} {t : κ → Bucket α}
    (h : Mirrors a key (Rows.view value) s t) (i : Fin u) (b : ℕ) :
    let p := rootStep a side s i b
    let q := keyed (root id) t (event key side value i)
    Mirrors a key (Rows.view value) p.1 q.1 ∧
    p.2.out.map (decode key value) = q.2.take b ∧
    p.2.reads = min b q.2.length := by
  have e := Rows.arrive_sim key value (s (a.addr i)) (side i) i b
  simp only [rootStep, keyed, event, ← h i]
  exact ⟨h.write ha i e.1, e.2⟩

theorem rootScan_exact [DecidableEq κ] {a : Layout u} {key : Fin u → κ}
    (ha : a.Exact key) (side : Fin u → Bool) (value : Fin u → α)
    (B : ℕ) (is : List (Fin u)) {s : Fin u → Rows u} {t : κ → Bucket α}
    (h : Mirrors a key (Rows.view value) s t) :
    (rootScan a side B s is).out.map (decode key value) =
      (run (keyed (root id)) t (is.map (event key side value))).2.take B := by
  induction is generalizing B s t with
  | nil => cases B <;> simp [rootScan, Report.zero, run]
  | cons i is ih =>
    cases B with
    | zero => simp [rootScan, Report.zero]
    | succ b =>
      obtain ⟨hs, ho, hr⟩ := rootStep_sim ha side value h i (b + 1)
      have sub (n : ℕ) : b + 1 - min (b + 1) n = b + 1 - n := by omega
      simp only [rootScan, Report.step, List.map_append, List.map_cons, run, ho, hr,
        ih _ hs, List.take_append, sub]

theorem rootPass_exact [DecidableEq κ] {a : Layout u} {key : Fin u → κ}
    (ha : a.Exact key) (side : Fin u → Bool) (value : Fin u → α) (B : ℕ) :
    (rootPass a side B).out.map (decode key value) =
      (run (keyed (root id)) (fun _ => empty)
        ((List.finRange u).map (event key side value))).2.take B :=
  rootScan_exact ha side value B _ (fun _ => rfl)

theorem root_ids [DecidableEq κ] (xs : Events κ α) (a : Layout xs.length)
    (ha : a.Exact (keys xs)) (B : ℕ) :
    (rootPass a (sides xs) B).out.map (decode (keys xs) id) =
      (run (keyed (root id)) (fun _ => empty) (numbered xs)).2.take B :=
  rootPass_exact ha _ id B

theorem root_decoded [DecidableEq κ] (xs : Events κ α) (a : Layout xs.length)
    (ha : a.Exact (keys xs)) (B : ℕ) :
    (rootPass a (sides xs) B).out.map (decode (keys xs) (values xs)) =
      (run (keyed (root id)) (fun _ => empty) xs).2.take B := by
  exact (rootPass_exact ha (sides xs) (values xs) B).trans
    (congrArg (fun es => (run (keyed (root id)) (fun _ => empty) es).2.take B) (events_eq xs))

theorem rootScan_visits (a : Layout u) (side : Fin u → Bool) (B : ℕ)
    (s : Fin u → Rows u) (is : List (Fin u)) :
    let r := rootScan a side B s is
    r.events ≤ is.length ∧ r.partners = r.out.length ∧ r.partners ≤ B ∧
      (r.events = is.length ∨ r.partners = B) := by
  induction is generalizing B s with
  | nil => cases B <;> simp [rootScan, Report.zero]
  | cons i is ih =>
    cases B with
    | zero => simp [rootScan, Report.zero]
    | succ b =>
      let p := rootStep a side s i (b + 1)
      have h : p.2.reads = p.2.out.length ∧ p.2.reads ≤ b + 1 :=
        Rows.arrive_visits _ _ _ _
      have ht := ih (b + 1 - p.2.reads) p.1
      simp only [rootScan, Report.step, List.length_cons, List.length_append, p] at h ht ⊢
      omega

/-- Early termination entails a full quota. Every single partner read
accounts for one retained output, including in a partially read burst. -/
theorem rootPass_visits (a : Layout u) (side : Fin u → Bool) (B : ℕ) :
    let r := rootPass a side B
    r.events ≤ u ∧ r.partners = r.out.length ∧ r.partners ≤ B ∧
      (r.events = u ∨ r.partners = B) := by
  simpa only [rootPass, List.length_finRange] using
    rootScan_visits a side B (fun _ => .blank) (List.finRange u)

end CVPRelease.Chronology
