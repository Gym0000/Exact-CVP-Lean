module

public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Online pairing on routed lists

The deterministic part of the fixed-budget pairing lemma. A list entry
is a record occurrence. The list product retains multiplicities even
when two records have equal values. All matches are oriented left first.
-/

@[expose] public section

namespace CVP.PairStream

variable {α β σ κ : Type*}

/-- Consume a record and exhaust its burst of outputs before reading the next one. -/
def run (step : σ → α → σ × List β) : σ → List α → σ × List β
  | s, [] => (s, [])
  | s, x :: xs =>
    let t := step s x
    let r := run step t.1 xs
    (r.1, t.2 ++ r.2)

theorem run_append (step : σ → α → σ × List β) (s : σ) (xs ys : List α) :
    run step s (xs ++ ys) =
      let first := run step s xs
      let last := run step first.1 ys
      (last.1, first.2 ++ last.2) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih => simp only [List.cons_append, run, ih, List.append_assoc]

theorem run_prefix (step : σ → α → σ × List β) (s : σ) {xs ys : List α}
    (h : xs <+: ys) : (run step s xs).2 <+: (run step s ys).2 := by
  obtain ⟨zs, rfl⟩ := h
  rw [run_append]
  exact List.prefix_append _ _

/-- A single group and key. The two lists keep the exact within-side order. -/
structure Bucket (α : Type*) where
  left : List α
  right : List α

def empty : Bucket α := ⟨[], []⟩

def insert (s : Bucket α) : α ⊕ α → Bucket α
  | .inl x => ⟨s.left ++ [x], s.right⟩
  | .inr y => ⟨s.left, s.right ++ [y]⟩

/-- Offline reference obtained by projecting the arrivals onto the two sides. -/
def split (xs : List (α ⊕ α)) : Bucket α :=
  ⟨xs.filterMap Sum.getLeft?, xs.filterMap Sum.getRight?⟩

theorem fold_insert (s : Bucket α) (xs : List (α ⊕ α)) :
    xs.foldl insert s = ⟨s.left ++ (split xs).left, s.right ++ (split xs).right⟩ := by
  induction xs generalizing s with
  | nil => simp [split]
  | cons x xs ih =>
    cases x <;> simp [ih, insert, split, List.filterMap_cons, Sum.getLeft?, Sum.getRight?]

/-- A closed middle bucket has forgotten both values and cannot reopen. -/
inductive Slot (α : Type*) where
  | vacant
  | waitingLeft (x : α)
  | waitingRight (y : α)
  | closed
  deriving DecidableEq

def middle : Slot α → α ⊕ α → Slot α × Option (α × α)
  | .vacant, .inl x => (.waitingLeft x, none)
  | .vacant, .inr y => (.waitingRight y, none)
  | .waitingLeft x, .inr y => (.closed, some (x, y))
  | .waitingRight y, .inl x => (.closed, some (x, y))
  | s, _ => (s, none)

def middleStep (s : Slot α) (x : α ⊕ α) : Slot α × List (α × α) :=
  let p := middle s x
  (p.1, p.2.toList)

def summary : Bucket α → Slot α
  | ⟨[], []⟩ => .vacant
  | ⟨x :: _, []⟩ => .waitingLeft x
  | ⟨[], y :: _⟩ => .waitingRight y
  | ⟨_ :: _, _ :: _⟩ => .closed

def firstPair (s : Bucket α) : List (α × α) :=
  (s.left.take 1).product (s.right.take 1)

private theorem middle_update (s : Bucket α) (x : α ⊕ α) :
    (middleStep (summary s) x).1 = summary (insert s x) ∧
    firstPair s ++ (middleStep (summary s) x).2 = firstPair (insert s x) := by
  obtain ⟨l, r⟩ := s
  cases l <;> cases r <;> cases x <;> exact ⟨rfl, rfl⟩

theorem middle_invariant (s : Bucket α) (xs : List (α ⊕ α)) :
    (run middleStep (summary s) xs).1 = summary (xs.foldl insert s) ∧
    firstPair s ++ (run middleStep (summary s) xs).2 = firstPair (xs.foldl insert s) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    obtain ⟨hs, hp⟩ := middle_update s x
    simp only [run, List.foldl_cons, hs, ← List.append_assoc, hp]
    exact ih _

/-- Exactly the first pair survives, independent of how many later
arrivals repeat either side. The final slot records whether the pair was made. -/
theorem middle_exact (xs : List (α ⊕ α)) :
    run middleStep .vacant xs = (summary (split xs), firstPair (split xs)) := by
  have e : xs.foldl insert empty = split xs := by rw [fold_insert]; rfl
  have h := middle_invariant empty xs
  rw [e] at h
  exact Prod.ext h.1 h.2

/-- On a new record only visit the opposite side, in arrival order.
The limiter is applied before constructing any pair values. -/
def root (limit : List α → List α) (s : Bucket α) :
    α ⊕ α → Bucket α × List (α × α)
  | .inl x => (insert s (.inl x), (limit s.right).map fun y => (x, y))
  | .inr y => (insert s (.inr y), (limit s.left).map fun x => (x, y))

def cross (s : Bucket α) : List (α × α) := s.left.product s.right

private theorem new_right (l r : List α) (y : α) :
    (l.product r ++ l.map (fun x => (x, y))).Perm (l.product (r ++ [y])) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    simp only [List.product, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    apply List.Perm.append_left
    exact (List.perm_middle).trans (List.Perm.cons _ ih)

private theorem root_update (s : Bucket α) (x : α ⊕ α) :
    (root id s x).1 = insert s x ∧
    (cross s ++ (root id s x).2).Perm (cross (insert s x)) := by
  cases x with
  | inl x =>
    refine ⟨rfl, ?_⟩
    simp [cross, insert, root, List.product, List.flatMap_append]
  | inr y => exact ⟨rfl, new_right s.left s.right y⟩

theorem root_invariant (s : Bucket α) (xs : List (α ⊕ α)) :
    (run (root id) s xs).1 = xs.foldl insert s ∧
    (cross s ++ (run (root id) s xs).2).Perm (cross (xs.foldl insert s)) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    obtain ⟨hs, hp⟩ := root_update s x
    simp only [run, List.foldl_cons, hs, ← List.append_assoc]
    exact ⟨(ih _).1, (hp.append_right _).trans (ih _).2⟩

/-- Each ordered pair of left and right occurrences appears exactly once.
The online order can differ from the row-major Cartesian product order. -/
theorem root_exact (xs : List (α ⊕ α)) :
    (run (root id) empty xs).1 = split xs ∧
    (run (root id) empty xs).2.Perm (cross (split xs)) := by
  have e : xs.foldl insert empty = split xs := by rw [fold_insert]; rfl
  have h := root_invariant empty xs
  rw [e] at h
  exact h

section Keys

variable [DecidableEq κ]

/-- Select a key without reordering arrivals or identifying equal values. -/
def atKey (k : κ) (xs : List (κ × α)) :=
  xs.filterMap fun p => if p.1 = k then some p.2 else none

/-- Group identifiers are part of the key. One transition updates one
bucket and tags the whole burst by the key of its triggering arrival. -/
def keyed (step : σ → α → σ × List β) (s : κ → σ) (p : κ × α) :
    (κ → σ) × List (κ × β) :=
  let t := step (s p.1) p.2
  (Function.update s p.1 t.1, t.2.map (Prod.mk p.1))

private theorem atKey_map (k j : κ) (xs : List α) :
    atKey k (xs.map (Prod.mk j)) = if j = k then xs else [] := by
  induction xs with
  | nil => simp [atKey]
  | cons x xs ih =>
    by_cases h : j = k <;> simp [atKey, h] at ih ⊢
    exact ih

private theorem atKey_append (k : κ) (xs ys : List (κ × α)) :
    atKey k (xs ++ ys) = atKey k xs ++ atKey k ys := List.filterMap_append

/-- Restriction to a single bucket commutes with the entire state machine,
including the final state in which later arrivals would resume. -/
theorem run_keyed (step : σ → α → σ × List β) (s : κ → σ) (k : κ) (xs : List (κ × α)) :
    ((run (keyed step) s xs).1 k, atKey k (run (keyed step) s xs).2) =
      run step (s k) (atKey k xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j, x⟩ := p
    have input : atKey k ((j, x) :: xs) =
        if j = k then x :: atKey k xs else atKey k xs := by
      by_cases h : j = k <;> simp [atKey, h]
    rw [run, input, atKey_append]
    let u := Function.update s j (step (s j) x).1
    have ht := ih u
    by_cases h : j = k
    · subst j
      simp only [u, Function.update_self] at ht
      simp only [keyed, atKey_map, ↓reduceIte, run]
      exact congrArg (fun z : σ × List β => (z.1, (step (s k) x).2 ++ z.2)) ht
    · have hu : u k = s k := Function.update_of_ne (Ne.symm h) _ _
      rw [hu] at ht
      simp only [keyed, atKey_map, h, ↓reduceIte, List.nil_append]
      exact ht

theorem middle_by_key (k : κ) (xs : List (κ × (α ⊕ α))) :
    atKey k (run (keyed middleStep) (fun _ => .vacant) xs).2 =
      firstPair (split (atKey k xs)) :=
  congrArg Prod.snd ((run_keyed middleStep (fun _ => .vacant) k xs).trans (middle_exact _))

theorem root_by_key (k : κ) (xs : List (κ × (α ⊕ α))) :
    (atKey k (run (keyed (root id)) (fun _ => empty) xs).2).Perm
      (cross (split (atKey k xs))) := by
  have h := congrArg Prod.snd (run_keyed (root id) (fun _ => empty) k xs)
  dsimp only at h
  rw [h]
  exact (root_exact (atKey k xs)).2

end Keys

variable {m : ℕ}

/-- The Boolean is false on the left and true on the right. A route is
listed from the leaf upwards, with the obligatory root digit separate. -/
abbrev Digit (m : ℕ) := Fin m × Bool

structure Record (m : ℕ) (α : Type*) where
  rootDigit : Digit m
  inner : List (Digit m)
  value : α

/-- A fixed depth J uses records with `inner.length + 1 = J`.
The transition is defined on every finite route, even for a ragged tree. -/
structure Rules (α κ : Type*) where
  key : ℕ → α → κ
  combine : ℕ → α → α → α

abbrev RootKey (m : ℕ) (κ : Type*) := Fin m × κ
abbrev MidKey (m : ℕ) (κ : Type*) := Digit m × List (Digit m) × Fin m × κ
abbrev Middle (m : ℕ) (α κ : Type*) := MidKey m κ → Slot α
abbrev RootEvent (m : ℕ) (α κ : Type*) := RootKey m κ × (α ⊕ α)
abbrev Edge (m : ℕ) (α κ : Type*) := RootKey m κ × α × α

structure Tree (m : ℕ) (α κ : Type*) where
  slots : Middle m α κ
  buckets : RootKey m κ → Bucket α

def initial : Tree m α κ := ⟨fun _ => .vacant, fun _ => empty⟩

def onSide (right : Bool) (x : α) : α ⊕ α := if right then .inr x else .inl x

variable [DecidableEq κ] (R : Rules α κ)

/-- Each middle key includes the entire remaining route and the group
at this level. Only a matched pair moves upwards. The local output
cannot contain two entries, as witnessed by `middle_at_most_one`. -/
def climb (r : Digit m) :
    List (Digit m) → α → Middle m α κ → Middle m α κ × Option (RootEvent m α κ)
  | [], x, s => (s, some ((r.1, R.key 0 x), onSide r.2 x))
  | d :: ds, x, s =>
    let level := ds.length + 1
    let k : MidKey m κ := (r, ds, d.1, R.key level x)
    let z := keyed middleStep s (k, onSide d.2 x)
    match z.2 with
    | [] => (z.1, none)
    | (_, l, y) :: _ => climb r ds (R.combine level l y) z.1

theorem middle_at_most_one (s : κ → Slot α) (p : κ × (α ⊕ α)) :
    (keyed middleStep s p).2.length ≤ 1 := by
  simp only [keyed, middleStep, List.length_map]
  cases (middle (s p.1) p.2).2 <;> simp

def rise (s : Middle m α κ) (x : Record m α) : Middle m α κ × List (RootEvent m α κ) :=
  let p := climb R x.rootDigit x.inner x.value s
  (p.1, p.2.toList)

/-- One actual input transition. The bounded version takes only the
remaining opposite-side prefix at the root, before pairing and mapping. -/
def push (limit : List α → List α) (s : Tree m α κ) (x : Record m α) :
    Tree m α κ × List (Edge m α κ) :=
  let p := climb R x.rootDigit x.inner x.value s.slots
  match p.2 with
  | none => (⟨p.1, s.buckets⟩, [])
  | some arrival =>
    let r := keyed (root limit) s.buckets arrival
    (⟨p.1, r.1⟩, r.2)

/-- Running each route completely before the next one has exactly the
same effect as processing all middle buckets and then the root stream. -/
theorem run_factors (s : Tree m α κ) (xs : List (Record m α)) :
    run (push R id) s xs =
      let a := run (rise R) s.slots xs
      let b := run (keyed (root id)) s.buckets a.2
      (⟨a.1, b.1⟩, b.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases e : (climb R x.rootDigit x.inner x.value s.slots).2 <;>
      simp only [run, push, rise, e, Option.toList, List.nil_append, List.cons_append, ih]

/-- The root bag of the routed machine projected onto one group and bucket. -/
theorem routed_root_exact (xs : List (Record m α)) (k : RootKey m κ) :
    (atKey k (run (push R id) initial xs).2).Perm
      (cross (split (atKey k (run (rise R) initial.slots xs).2))) := by
  rw [run_factors]
  exact root_by_key k _

def emit (p : Edge m α κ) : α := R.combine 0 p.2.1 p.2.2

def outputs (xs : List (Record m α)) : List α :=
  (run (push R id) initial xs).2.map (emit R)

theorem outputs_prefix {xs ys : List (Record m α)} (h : xs <+: ys) :
    outputs R xs <+: outputs R ys := (run_prefix (push R id) initial h).map _

private theorem root_limit (B : ℕ) (s : RootKey m κ → Bucket α) (x : RootEvent m α κ) :
    keyed (root (List.take B)) s x =
      ((keyed (root id) s x).1, (keyed (root id) s x).2.take B) := by
  obtain ⟨k, x⟩ := x
  cases x <;> simp only [keyed, root, List.map_take, id]

theorem push_limit (B : ℕ) (s : Tree m α κ) (x : Record m α) :
    push R (List.take B) s x = ((push R id s x).1, (push R id s x).2.take B) := by
  cases e : (climb R x.rootDigit x.inner x.value s.slots).2 with
  | none => simp [push, e]
  | some y => simp only [push, e, root_limit]

/-- Remaining input and output budgets are checked before reading any
further record. The first component counts inputs actually consumed. A
final input is processed even when it uses the last unit of input fuel.
The root scans at most B old partners when B output places remain. -/
def limited : ℕ → ℕ → Tree m α κ → List (Record m α) → ℕ × List (Edge m α κ)
  | 0, _, _, _ => (0, [])
  | _ + 1, 0, _, _ => (0, [])
  | _ + 1, _ + 1, _, [] => (0, [])
  | T + 1, B + 1, s, x :: xs =>
    let p := push R (List.take (B + 1)) s x
    let q := limited T (B + 1 - p.2.length) p.1 xs
    (q.1 + 1, p.2 ++ q.2)

theorem limited_bounds (T B : ℕ) (s : Tree m α κ) (xs : List (Record m α)) :
    let out := limited R T B s xs
    out.1 ≤ min T xs.length ∧ out.2.length ≤ B ∧
      (out.1 = min T xs.length ∨ out.2.length = B) := by
  induction T generalizing B s xs with
  | zero => simp [limited]
  | succ T ih =>
    cases B with
    | zero => simp [limited]
    | succ B =>
      cases xs with
      | nil => simp [limited]
      | cons x xs =>
        have h := ih (B + 1 - ((push R id s x).2.take (B + 1)).length) (push R id s x).1 xs
        simp only [limited, push_limit, List.length_take, List.length_append, List.length_cons] at h ⊢
        omega

/-- The actual early-stopping algorithm retains exactly a prefix of the
unbounded output at the input cutoff, even within a multi-output burst. -/
theorem limited_exact (T B : ℕ) (s : Tree m α κ) (xs : List (Record m α)) :
    (limited R T B s xs).2 = (run (push R id) s (xs.take T)).2.take B := by
  induction T generalizing B s xs with
  | zero => simp [limited, run]
  | succ T ih =>
    cases B with
    | zero => simp [limited]
    | succ B =>
      cases xs with
      | nil => simp [limited, run]
      | cons x xs =>
        simp only [limited, push_limit, ih, List.take_succ_cons, run, List.take_append,
          List.length_take]
        rw [show B + 1 - min (B + 1) (push R id s x).2.length =
          B + 1 - (push R id s x).2.length by omega]

def capped (T B : ℕ) (xs : List (Record m α)) : List α :=
  (limited R T B initial xs).2.map (emit R)

theorem capped_exact (T B : ℕ) (xs : List (Record m α)) :
    capped R T B xs = (outputs R (xs.take T)).take B := by
  rw [capped, limited_exact, List.map_take, outputs]

theorem capped_prefix (T B : ℕ) (xs : List (Record m α)) : capped R T B xs <+: outputs R xs := by
  rw [capped_exact]
  exact (List.take_prefix ..).trans (outputs_prefix R (List.take_prefix ..))

private theorem prefix_cut {xs ys : List α} (h : xs <+: ys) {k : ℕ} (hk : xs.length ≤ k) :
    xs <+: ys.take k := by
  obtain ⟨zs, rfl⟩ := h
  rw [List.take_append, List.take_of_length_le hk]
  exact List.prefix_append _ _

/-- A favorable random prefix in the analysis can be compared with the
algorithm's actual output without generating the random prefix length. -/
theorem retained {T B : ℕ} {xs ys : List (Record m α)} (h : xs <+: ys)
    (ht : xs.length ≤ T) (hb : (outputs R xs).length ≤ B) :
    outputs R xs <+: capped R T B ys := by
  rw [capped_exact]
  exact prefix_cut (outputs_prefix R (prefix_cut h ht)) hb

/-- Pointwise event implication, with both possible overflows explicit. -/
theorem hit_or_overflow (T B : ℕ) {xs ys : List (Record m α)} (h : xs <+: ys)
    {good : α → Prop} (hit : ∃ x ∈ outputs R xs, good x) :
    (∃ x ∈ capped R T B ys, good x) ∨ T < xs.length ∨ B < (outputs R xs).length := by
  by_cases ht : xs.length ≤ T
  · by_cases hb : (outputs R xs).length ≤ B
    · obtain ⟨x, hm, hg⟩ := hit
      exact .inl ⟨x, (retained R h ht hb).subset hm, hg⟩
    · exact .inr (.inr (Nat.lt_of_not_le hb))
  · exact .inr (.inl (Nat.lt_of_not_le ht))

/-! ## Layer decomposition of the routed machine -/

abbrev MidEvent (m : ℕ) (α κ : Type*) := MidKey m κ × (α ⊕ α)
abbrev MidEdge (m : ℕ) (α κ : Type*) := MidKey m κ × α × α

/-- The first dictionary operation on a path with a middle digit. -/
def enter (r d : Digit m) (ds : List (Digit m)) (x : α) : MidEvent m α κ :=
  ((r, ds, d.1, R.key (ds.length + 1) x), onSide d.2 x)

def entries (xs : List (Record m α)) : List (MidEvent m α κ) :=
  xs.filterMap fun p => match p.inner with
  | [] => none
  | d :: ds => some (enter R p.rootDigit d ds p.value)

/-- Forward exactly the unspent part of the matched records' route. -/
def forward (p : MidEdge m α κ) : Record m α :=
  ⟨p.1.1, p.1.2.1, R.combine (p.1.2.1.length + 1) p.2.1 p.2.2⟩

def layerPairs (xs : List (Record m α)) : List (MidEdge m α κ) :=
  (run (keyed middleStep) (fun _ => .vacant) (entries R xs)).2

def layer (xs : List (Record m α)) : List (Record m α) :=
  (layerPairs R xs).map (forward R)

theorem layer_first_pair (k : MidKey m κ) (xs : List (Record m α)) :
    atKey k (layerPairs R xs) = firstPair (split (atKey k (entries R xs))) :=
  middle_by_key _ _

private def overlay (n : ℕ) (s t : Middle m α κ) : Middle m α κ :=
  fun k => if k.2.1.length = n then s k else t k

private theorem keyed_overlay (n : ℕ) (s t : Middle m α κ) (p : MidEvent m α κ) :
    keyed middleStep (overlay n s t) p =
      if p.1.2.1.length = n then
        (overlay n (keyed middleStep s p).1 t, (keyed middleStep s p).2)
      else (overlay n s (keyed middleStep t p).1, (keyed middleStep t p).2) := by
  by_cases h : p.1.2.1.length = n
  · have he : overlay n s t p.1 = s p.1 := ite_eq_left h
    simp only [keyed, he, h, ↓reduceIte, Prod.mk.injEq, and_true]
    funext k
    by_cases eq : k = p.1
    · subst k; simp [overlay, h]
    · simp only [overlay, Function.update_of_ne eq]
  · have he : overlay n s t p.1 = t p.1 := ite_eq_right h
    simp only [keyed, he, h, ↓reduceIte, Prod.mk.injEq, and_true]
    funext k
    by_cases eq : k = p.1
    · subst k; simp [overlay, h]
    · simp only [overlay, Function.update_of_ne eq]

private theorem climb_below (n : ℕ) (s t : Middle m α κ) (r : Digit m)
    (ds : List (Digit m)) (x : α) (hle : ds.length ≤ n) :
    climb R r ds x (overlay n s t) =
      (overlay n s (climb R r ds x t).1, (climb R r ds x t).2) := by
  induction ds generalizing x t with
  | nil => rfl
  | cons d ds ih =>
    have h : ds.length ≠ n := by simp only [List.length_cons] at hle; omega
    simp only [climb, keyed_overlay, h, ↓reduceIte]
    split
    · rfl
    · exact ih _ _ (by simp only [List.length_cons] at hle; omega)

private theorem rise_first (s t : Middle m α κ) (r d : Digit m) (ds : List (Digit m)) (x : α) :
    rise R (overlay ds.length s t) ⟨r, d :: ds, x⟩ =
      let p := keyed middleStep s (enter R r d ds x)
      let q := run (rise R) t (p.2.map (forward R))
      (overlay ds.length p.1 q.1, q.2) := by
  simp only [rise, climb, keyed_overlay, ↓reduceIte, enter]
  let k : MidKey m κ := (r, ds, d.1, R.key (ds.length + 1) x)
  cases h : (middle (s k) (onSide d.2 x)).2 with
  | none =>
    unfold k at h
    simp only [keyed, middleStep, h, Option.toList, List.map_nil, run]
  | some a =>
    unfold k at h
    simp only [keyed, middleStep, h, Option.toList, List.map_cons, List.map_nil,
      forward, run, rise, List.append_nil]
    rw [climb_below R _ _ _ _ _ _ (Nat.le_refl ds.length)]

private theorem decompose_layer (n : ℕ) (xs : List (Record m α))
    (depth : ∀ p ∈ xs, p.inner.length = n + 1) (s t : Middle m α κ) :
    run (rise R) (overlay n s t) xs =
      let p := run (keyed middleStep) s (entries R xs)
      let q := run (rise R) t (p.2.map (forward R))
      (overlay n p.1 q.1, q.2) := by
  induction xs generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r, path, x⟩ := x
    obtain ⟨hlen, hxs⟩ := List.forall_mem_cons.mp depth
    cases path with
    | nil => simp at hlen
    | cons d ds =>
      change ds.length + 1 = n + 1 at hlen
      have hn := Nat.succ.inj hlen
      subst n
      have hentry : entries R (⟨r, d :: ds, x⟩ :: xs) = enter R r d ds x :: entries R xs := rfl
      simp only [run, rise_first, ih hxs, hentry, List.map_append, run_append]

/-- Peeling off a complete layer preserves the exact chronological root
edges. Lower and upper slots are disjoint because their remaining path
lengths differ. Each matched edge shortens the path by one digit. -/
theorem routed_layer (n : ℕ) (xs : List (Record m α))
    (depth : ∀ p ∈ xs, p.inner.length = n + 1) :
    (run (push R id) initial xs).2 = (run (push R id) initial (layer R xs)).2 := by
  have eq := congrArg Prod.snd (decompose_layer R n xs depth initial.slots initial.slots)
  have start : overlay n (initial : Tree m α κ).slots initial.slots = initial.slots := by
    funext k
    simp [overlay]
  rw [start] at eq
  change (run (rise R) initial.slots xs).2 = (run (rise R) initial.slots (layer R xs)).2 at eq
  simp only [run_factors, eq]

private theorem tags_preserved (step : σ → α → σ × List β) (s : κ → σ) (test : κ → Prop)
    {xs : List (κ × α)} (h : ∀ p ∈ xs, test p.1) :
    ∀ p ∈ (run (keyed step) s xs).2, test p.1 := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    intro p hp
    rw [run] at hp
    rcases List.mem_append.mp hp with hm | hm
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      exact h1
    · exact ih _ h2 _ hm

theorem layer_depth (n : ℕ) (xs : List (Record m α))
    (depth : ∀ p ∈ xs, p.inner.length = n + 1) :
    ∀ p ∈ layer R xs, p.inner.length = n := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  have tags : ∀ e ∈ entries R xs, e.1.2.1.length = n := by
    intro e he
    obtain ⟨⟨r, path, x⟩, hmem, eq⟩ := List.mem_filterMap.mp he
    have hlen := depth _ hmem
    cases path with
    | nil => simp at hlen
    | cons d ds =>
      change some (enter R r d ds x) = some e at eq
      rw [← Option.some.inj eq]
      exact Nat.succ.inj hlen
  exact tags_preserved middleStep (fun _ => .vacant)
    (fun k : MidKey m κ => k.2.1.length = n) tags _ he

/-- Layer-by-layer reference for fixed-depth input. -/
def layers : ℕ → List (Record m α) → List (Record m α)
  | 0, xs => xs
  | n + 1, xs => layers n (layer R xs)

def direct (p : Record m α) : RootEvent m α κ :=
  ((p.rootDigit.1, R.key 0 p.value), onSide p.rootDigit.2 p.value)

private theorem direct_arrivals (s : Middle m α κ) (xs : List (Record m α))
    (depth : ∀ p ∈ xs, p.inner.length = 0) :
    run (rise R) s xs = (s, xs.map (direct R)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp depth
    simp only [run, rise, List.length_eq_zero_iff.mp h1, climb, ih h2, List.map_cons, direct]
    rfl

/-- The interleaved online machine and the iterated layer computation
produce exactly the same list of root edges, including the tie order
among multiple outputs triggered by one arrival. -/
theorem online_eq_layers (n : ℕ) (xs : List (Record m α))
    (depth : ∀ p ∈ xs, p.inner.length = n) :
    (run (push R id) initial xs).2 =
      (run (keyed (root id)) (fun _ => empty) ((layers R n xs).map (direct R))).2 := by
  induction n generalizing xs with
  | zero =>
    rw [run_factors]
    simp only [direct_arrivals R _ xs depth, layers, initial]
  | succ n ih =>
    rw [routed_layer R n xs depth, layers]
    exact ih _ (layer_depth R n xs depth)

/-- Ready for counting with multiplicities. Project each middle layer
using `layer_first_pair`, then count the full product in each root bucket. -/
theorem layers_bag (n : ℕ) (xs : List (Record m α))
    (depth : ∀ p ∈ xs, p.inner.length = n) (k : RootKey m κ) :
    (atKey k (run (push R id) initial xs).2).Perm
      (cross (split (atKey k ((layers R n xs).map (direct R))))) := by
  rw [online_eq_layers R n xs depth]
  exact root_by_key k _

/-- An arbitrary success predicate may be evaluated over the offline
product. In particular two equal values at different positions count twice. -/
theorem root_success_count (n : ℕ) (xs : List (Record m α))
    (depth : ∀ p ∈ xs, p.inner.length = n) (k : RootKey m κ) (test : α × α → Bool) :
    (atKey k (run (push R id) initial xs).2).countP test =
      (cross (split (atKey k ((layers R n xs).map (direct R))))).countP test :=
  (layers_bag R n xs depth k).countP_eq test

theorem root_card (n : ℕ) (xs : List (Record m α))
    (depth : ∀ p ∈ xs, p.inner.length = n) (k : RootKey m κ) :
    let s := split (atKey k ((layers R n xs).map (direct R)))
    (atKey k (run (push R id) initial xs).2).length = s.left.length * s.right.length :=
  (layers_bag R n xs depth k).length_eq.trans (List.length_product _ _)

theorem layer_card (xs : List (Record m α)) (k : MidKey m κ) :
    let s := split (atKey k (entries R xs))
    (atKey k (layerPairs R xs)).length = min 1 s.left.length * min 1 s.right.length := by
  intro s
  rw [layer_first_pair]
  exact (List.length_product _ _).trans
    (congrArg₂ Nat.mul List.length_take List.length_take)

/-- Per successful edge, the possible distinct edges sharing a right
endpoint are the other left occurrences, and conversely. When both
sides have length at most one, nothing was lost. -/
theorem layer_loss (xs : List (Record m α)) (k : MidKey m κ) (test : α × α → Bool) :
    let s := split (atKey k (entries R xs))
    let all := (cross s).countP test
    let chosen := (atKey k (layerPairs R xs)).countP test
    all ≤ chosen + all * (s.left.length - 1) + all * (s.right.length - 1) := by
  intro s all chosen
  by_cases hl : s.left.length ≤ 1
  · by_cases hr : s.right.length ≤ 1
    · have he : firstPair s = cross s := by
        rw [firstPair, List.take_of_length_le hl, List.take_of_length_le hr, cross]
      have eq : chosen = all := by
        unfold chosen all
        rw [layer_first_pair]
        exact congrArg (List.countP test) he
      omega
    · have h := Nat.le_mul_of_pos_right all (show 0 < s.right.length - 1 by omega)
      omega
  · have h := Nat.le_mul_of_pos_right all (show 0 < s.left.length - 1 by omega)
    omega

end CVP.PairStream
