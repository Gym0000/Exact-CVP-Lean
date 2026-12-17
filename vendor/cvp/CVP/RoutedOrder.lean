module

public import CVP.PoissonRoutes

/-!
# Restriction to a subtree preserves the ordered output stream

The state stored at an internal key is local to that key. Erasing all
other keys commutes with a run, even for outputs that have the same
value. This lets an independence statement about input lists be used
at a parent after the children's complete online processing.
-/

@[expose] public section
namespace CVP.PairStream

variable {α β κ ι σ : Type*} {m : ℕ}

def retag (g : κ → Option ι) (xs : List (κ × α)) :=
  xs.filterMap fun a => (g a.1).map (fun k => (k, a.2))

private theorem retag_map (g : κ → Option ι) (k : κ) (xs : List α) :
    retag g (xs.map (Prod.mk k)) =
      match g k with
      | none => []
      | some a => xs.map (Prod.mk a) := by
  cases h : g k <;> simp [retag, List.filterMap_map, h]

theorem retag_run [DecidableEq κ] [DecidableEq ι]
    (f : ι → κ) (g : κ → Option ι) (inv : ∀ a i, g a = some i ↔ a = f i)
    (step : σ → α → σ × List β) (s : κ → σ) (xs : List (κ × α)) :
    retag g (run (keyed step) s xs).2 =
      (run (keyed step) (s ∘ f) (retag g xs)).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,x⟩ := p
    have cat (a b : List (κ × β)) :
        retag g (a ++ b) = retag g a ++ retag g b := List.filterMap_append
    rw [run, cat, ih]
    simp only [keyed, retag_map]
    cases h : g k with
    | none =>
      have keep (v : σ) : Function.update s k v ∘ f = s ∘ f := by
        funext j
        have ne : f j ≠ k := fun eq => by have := (inv k j).mpr eq.symm; simp [h] at this
        simp [Function.update_of_ne ne]
      simp [keep, retag, h]
    | some i =>
      have he : k = f i := (inv k i).mp h
      subst k
      have update (v : σ) : Function.update s (f i) v ∘ f =
          Function.update (s ∘ f) i v := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · have ne : f j ≠ f i := fun eq =>
            hj (Option.some.inj (((inv (f i) j).mpr eq.symm).symm.trans h))
          simp [Function.update_of_ne ne, Function.update_of_ne hj]
      simp [update, retag, h, run, keyed]

variable [DecidableEq κ] (R : Rules α κ)

/-- A child sees the same rule with every depth increased by one. -/
def down : Rules α κ :=
  ⟨fun j => R.key (j+1), fun j => R.combine (j+1)⟩

def midAtRoot (xs : List (Record m α)) : List α :=
  (run (keyed middleStep) (fun _ => .vacant) (xs.map (direct R))).2.map
    (fun e => R.combine 0 e.2.1 e.2.2)

def subOut (k : ℕ) (xs : List (Record m α)) : List α := midAtRoot R (layers R k xs)

def insideKey (r : Digit m) (i : MidKey m κ) : MidKey m κ :=
  (r, i.2.1 ++ [i.1], i.2.2)

def stripKey (r : Digit m) (i : MidKey m κ) : Option (MidKey m κ) :=
  if i.1 = r then
    match i.2.1.reverse with
    | [] => none
    | d :: ds => some (d, ds.reverse, i.2.2)
  else none

omit [DecidableEq κ] in
theorem strip_inside (r : Digit m) (k i : MidKey m κ) :
    stripKey r k = some i ↔ k = insideKey r i := by
  obtain ⟨r',ds,a⟩ := k
  obtain ⟨d,tail,b⟩ := i
  induction ds using List.reverseRecOn with
  | nil => simp [stripKey, insideKey]
  | append_singleton ds e _ =>
    by_cases h : r' = r <;> simp [stripKey, insideKey, h, and_comm, and_left_comm]

open CVP.Poisson (children leafLists peel)

omit [DecidableEq κ] in
private theorem strip_entries (xs : List (Record m α)) (r : Digit m) :
    retag (stripKey r) (entries R xs) = entries (down R) (children xs r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q, path, x⟩ := x
    cases path with
    | nil => simpa [entries, children, Poisson.split, atKey, List.filterMap_cons, peel] using ih
    | cons c ds =>
      induction ds using List.reverseRecOn with
      | nil =>
        by_cases h : q = r <;>
          simpa [entries, retag, children, Poisson.split, atKey, List.filterMap_cons, peel, stripKey, enter, h] using ih
      | append_singleton ds d _ =>
        by_cases h : q = r <;>
          simp [entries, retag, children, Poisson.split, atKey, peel, stripKey,
            enter, down, h, List.reverse_cons] at ih ⊢
        all_goals exact ih

omit [DecidableEq κ] in
private theorem strip_forward (pairs : List (MidEdge m α κ)) (r : Digit m) :
    children (pairs.map (forward R)) r =
      (retag (stripKey r) pairs).map (forward (down R)) := by
  induction pairs with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨⟨a, ds, b⟩, x⟩ := e
    induction ds using List.reverseRecOn with
    | nil =>
      by_cases h : a = r <;>
        simpa [children, Poisson.split, atKey, List.filterMap_cons, peel, forward, retag, stripKey, h] using ih
    | append_singleton ds c _ =>
      by_cases h : a = r <;>
        simpa [children, Poisson.split, atKey, List.filterMap_cons, peel, forward, retag, stripKey, down, h] using ih

/-- Commute dropping the top digit with processing one bottom layer. -/
theorem children_layer (xs : List (Record m α)) (r : Digit m) :
    children (layer R xs) r = layer (down R) (children xs r) := by
  rw [layer, strip_forward, layerPairs, retag_run (insideKey r) _ (strip_inside r), strip_entries]
  rfl

def finalKey (r : Digit m) (i : RootKey m κ) : MidKey m κ := (r, [], i)
def stripFinal (r : Digit m) (i : MidKey m κ) : Option (RootKey m κ) :=
  if i.1 = r ∧ i.2.1 = [] then some i.2.2 else none

omit [DecidableEq κ] in
theorem strip_final (r : Digit m) (k : MidKey m κ) (i : RootKey m κ) :
    stripFinal r k = some i ↔ k = finalKey r i := by
  obtain ⟨a, ds, b⟩ := k
  simp [stripFinal, finalKey, and_assoc]

omit [DecidableEq κ] in
private theorem final_entries (xs : List (Record m α)) (r : Digit m)
    (hd : ∀ x ∈ xs, x.inner.length = 1) :
    retag (stripFinal r) (entries R xs) = (children xs r).map (direct (down R)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h, hs⟩ := List.forall_mem_cons.mp hd
    obtain ⟨d,ds,a⟩ := x
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (show ds.length = 1 from h)
    by_cases he : d = r <;>
      simpa [retag, stripFinal, entries, enter, children, Poisson.split, atKey,
        peel, direct, down, he] using ih hs

omit [DecidableEq κ] in
private theorem final_outputs (es : List (MidEdge m α κ)) (r : Digit m)
    (h : ∀ e ∈ es, e.1.2.1.length = 0) :
    leafLists (es.map (forward R)) r =
      (retag (stripFinal r) es).map (fun e => (down R).combine 0 e.2.1 e.2.2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨h, hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨⟨a, ds, b⟩, x⟩ := e
    obtain rfl := List.length_eq_zero_iff.mp (show ds.length = 0 from h)
    by_cases he : a = r <;>
      simpa [leafLists, Poisson.split, atKey, retag, stripFinal, forward, down, he] using ih hs

/-- Running the last middle layer at a parent is exactly processing its
children with a closing root instead of an all-pairs root. -/
theorem final_layer (xs : List (Record m α)) (r : Digit m)
    (hd : ∀ x ∈ xs, x.inner.length = 1) :
    leafLists (layer R xs) r = midAtRoot (down R) (children xs r) := by
  have h : ∀ e ∈ layerPairs R xs, e.1.2.1.length = 0 :=
    fun e he => layer_depth R 0 xs hd (forward R e) (List.mem_map_of_mem he)
  rw [layer, final_outputs R _ r h, layerPairs, retag_run (finalKey r) _ (strip_final r),
    final_entries R xs r hd]
  rfl

/-- In particular, not just the bag but the order at a child is
independent of how other subtrees were interleaved. -/
theorem ordered_children (k : ℕ) (xs : List (Record m α))
    (hd : ∀ x ∈ xs, x.inner.length = k + 1) (r : Digit m) :
    leafLists (layers R (k+1) xs) r = subOut (down R) k (children xs r) := by
  induction k generalizing xs with
  | zero => exact final_layer R xs r hd
  | succ k ih =>
    rw [layers, ih _ (layer_depth R (k+1) xs hd), children_layer]
    rfl

end CVP.PairStream
