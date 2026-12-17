import ExactCVP.ReleaseRootDigitsForest

/-!
# A full binary tree with one prescribed output

For the boundary tests we want an actual nonempty output. Give every leaf
the same mark, and assign the two sides of each inner key consecutively.
Each remaining route determines its own key. Closing it cannot consume a
sibling needed elsewhere. The chronological layer theorem then removes
exactly one digit from each surviving route.
-/

namespace CVPRelease.RootDigits.Witness

open CVP CVP.PairStream CVP.IntegerAveraging

variable {l N : ℕ}

abbrev Route (N : ℕ) := Digit N × List (Digit N)

def branch (g : Fin N) (x : Route N) (b : Bool) : Route N :=
  (x.1, (g,b) :: x.2)

def expand (g : Fin N) (xs : List (Route N)) : List (Route N) :=
  xs.flatMap fun x => [branch g x false, branch g x true]

def records (z : Vec l) (xs : List (Route N)) : List (Record N (Vec l)) :=
  xs.map fun x => ⟨x.1,x.2,z⟩

variable (g : Fin N) (z : Vec l) (key : ℕ → Vec l → Vec l)

theorem expand_cons (x : Route N) (xs : List (Route N)) :
    expand g (x :: xs) = branch g x false :: branch g x true :: expand g xs := rfl

theorem expand_length (xs : List (Route N)) :
    (expand g xs).length = xs.length * 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [expand_cons, List.length_cons, List.length_cons, ih, List.length_cons,
      Nat.succ_mul]

theorem branch_mem (x : Route N) (xs : List (Route N)) (b : Bool)
    (h : branch g x b ∈ expand g xs) : x ∈ xs := by
  obtain ⟨y, hy, eq⟩ := List.mem_flatMap.mp h
  have same (a : Bool) (e : branch g x b = branch g y a) : x = y :=
    congrArg (fun p : Route N => (p.1,p.2.tail)) e
  rcases List.mem_cons.mp eq with e | e
  · exact (same _ e).symm ▸ hy
  · exact (same _ (List.mem_singleton.mp e)).symm ▸ hy

theorem expand_nodup {xs : List (Route N)} (h : xs.Nodup) : (expand g xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    rw [expand_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, fun hit => fresh (branch_mem g x xs _ hit), ih rest⟩
    intro hit
    rcases List.mem_cons.mp hit with e | h'
    · simp [branch] at e
    · exact fresh (branch_mem g x xs _ h')

theorem expand_depth {j : ℕ} {xs : List (Route N)} (h : ∀ x ∈ xs, x.2.length = j) :
    ∀ x ∈ expand g xs, x.2.length = j+1 := by
  intro x hx
  obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact congrArg Nat.succ (h y hy)

theorem fixed_point : midpoint z z = z := by
  funext i
  have h := midpoint_bounds z z i
  omega

def slot (g : Fin N) (z : Vec l) (key : ℕ → Vec l → Vec l) (x : Route N) : MidKey N (Vec l) :=
  (x.1, x.2, g, (IntegerTree.rules key).key (x.2.length+1) z)

theorem slot_inj : Function.Injective (slot g z key) := by
  intro x y he
  exact congrArg (fun p : MidKey N (Vec l) => (p.1,p.2.1)) he

/-- The middle dictionary sees exactly two complementary inputs per key. -/
theorem pair_layer (xs : List (Route N)) (nd : xs.Nodup) (s : Middle N (Vec l) (Vec l))
    (hs : ∀ x ∈ xs, s (slot g z key x) = .vacant) :
    let R := IntegerTree.rules key
    (run (keyed middleStep) s (entries R (records z (expand g xs)))).2.map (forward R) =
      records z xs := by
  intro R
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    let k := slot g z key x
    let s' := Function.update s k Slot.closed
    have next : ∀ y ∈ xs, s' (slot g z key y) = .vacant := by
      intro y hy
      have ne : slot g z key y ≠ k := fun eq => fresh ((slot_inj g z key eq) ▸ hy)
      rw [show s' = Function.update s k Slot.closed from rfl, Function.update_of_ne ne]
      exact hs y (List.mem_cons_of_mem _ hy)
    have head : s k = .vacant := hs _ List.mem_cons_self
    have pair : entries R (records z (expand g (x::xs))) =
        (k, Sum.inl z) :: (k, Sum.inr z) :: entries R (records z (expand g xs)) := rfl
    have first : keyed middleStep s (k, Sum.inl z) =
        (Function.update s k (.waitingLeft z), []) := by
      rw [keyed, head]
      rfl
    have second : keyed middleStep (Function.update s k (.waitingLeft z)) (k, Sum.inr z) =
        (s', [(k,z,z)]) := by
      simp only [keyed, Function.update_self, Function.update_idem]
      rfl
    have combine : forward R (k,z,z) = (⟨x.1,x.2,z⟩ : Record N (Vec l)) := by
      change (⟨x.1,x.2,midpoint z z⟩ : Record N (Vec l)) = _
      rw [fixed_point]
    simp only [pair, run, first, second, List.nil_append, List.cons_append, List.map_cons,
      combine, ih rest s' next]
    rfl

include g in
/-- Exactly a single output, for any key function and any signed vector. -/
theorem routed (j : ℕ) :
    ∃ xs : List (Route N), xs.Nodup ∧ xs.length = 2^(j+1) ∧
      (∀ x ∈ xs, x.2.length = j) ∧
      outputs (IntegerTree.rules key) (records z xs) = [z] := by
  induction j with
  | zero =>
    refine ⟨[((g,false),[]),((g,true),[])], by simp, rfl, by simp, ?_⟩
    simp only [outputs, records, List.map_cons, List.map_nil, run, push, climb,
      onSide, Bool.false_eq_true, ↓reduceIte, keyed, initial, root, empty, PairStream.insert,
      Function.update_self, id_eq, List.nil_append, List.cons_append]
    exact congrArg (fun y => [y]) (fixed_point z)
  | succ j ih =>
    obtain ⟨xs, nd, len, depth, out⟩ := ih
    have hd := expand_depth g depth
    refine ⟨expand g xs, expand_nodup g nd, by rw [expand_length, len, pow_succ _ (j+1)], hd, ?_⟩
    have routes : ∀ p ∈ records z (expand g xs), p.inner.length = j+1 := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact hd x hx
    have step : layer (IntegerTree.rules key) (records z (expand g xs)) = records z xs :=
      pair_layer g z key xs nd (fun _ => .vacant) (fun _ _ => rfl)
    rw [outputs, routed_layer _ j _ routes, step]
    exact out

#print axioms Route
#print axioms branch
#print axioms expand
#print axioms records
#print axioms slot
#print axioms expand_cons
#print axioms expand_length
#print axioms branch_mem
#print axioms expand_nodup
#print axioms expand_depth
#print axioms fixed_point
#print axioms slot_inj
#print axioms pair_layer
#print axioms routed

end CVPRelease.RootDigits.Witness
