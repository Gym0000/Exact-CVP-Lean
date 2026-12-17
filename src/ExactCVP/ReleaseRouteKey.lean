import CVP.CircleKeys
import CVP.CircleTree
import CVP.PairStream
import Mathlib
import ExactCVP.ReleaseRouteKeyRelabel

/-!
# Executable scalar grouping for a layer of the circular tree

* `vectorKey_eq_rules` connects the row computation to the chosen basis.
* `midCode_eq_iff` and `directCode_eq_iff` characterize collisions.
* `midCode_four` and `rootCode_four` give concrete inventory widths.
* `midPairs_exact` and `rootPairs_exact` preserve the complete ordered streams.

The reference uses a constant initial dictionary and updates it once per
arrival. The radix appears only in arithmetic. There is no enumeration of
keys, and these statements do not assign a RAM cost to function updates.
-/

namespace CVPRelease.RouteKey

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream

variable {d m n N h : ℕ}

section Reference

variable (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- The rules on concrete rows require only a binary matrix and a permutation. -/
def rowRules : Rules (Vec n) (Vec n) where
  key := vectorKey M order
  combine _ := midpoint

/-- Infer the level from the unspent path in an event. -/
def midTag (k : MidKey N (Vec n)) : ℕ := packMid (k.2.1.length + 1) k

/-- One scalar tag per middle arrival. The current side remains in the payload. -/
def midRows (xs : List (Record N (Vec n))) : List (ℕ × (Vec n ⊕ Vec n)) :=
  (entries (rowRules M order) xs).map (retag midTag)

/-- The corresponding root arrivals use neither the matrix nor the permutation. -/
def rootRows (xs : List (Record N (Vec n))) : List (ℕ × (Vec n ⊕ Vec n)) :=
  xs.map fun p => (directCode p, onSide p.rootDigit.2 p.value)

/-- Match the first pair for each encountered middle code. -/
def midPairs (xs : List (Record N (Vec n))) : List (ℕ × Vec n × Vec n) :=
  (run (keyed middleTick) (fun _ => .vacant) (midRows M order xs)).2

/-- At the root all opposite-side occurrences participate in arrival order. -/
def rootPairs (xs : List (Record N (Vec n))) : List (ℕ × Vec n × Vec n) :=
  (run (keyed (root id)) (fun _ => empty) (rootRows xs)).2

theorem midRows_cons (r a : Digit N) (ds : List (Digit N)) (x : Vec n)
    (xs : List (Record N (Vec n))) :
    midRows M order (⟨r, a :: ds, x⟩ :: xs) =
      (midCode M order r a ds x, onSide a.2 x) :: midRows M order xs := rfl

theorem midRows_length (xs : List (Record N (Vec n))) :
    (midRows M order xs).length ≤ xs.length := by
  rw [midRows, List.length_map]
  exact List.length_filterMap_le _ _

theorem rootRows_length (xs : List (Record N (Vec n))) :
    (rootRows xs).length = xs.length := List.length_map _

end Reference

section Domains

/-- The valid middle keys for a layer with h unspent middle digits. -/
def MidDomain (N n h : ℕ) : Set (MidKey N (Vec n)) :=
  {k | k.2.1.length = h ∧ Fits (h + 1) N k.2.2.2}

theorem midTag_injOn (N n h : ℕ) : Set.InjOn midTag (MidDomain N n h) := by
  intro k hk t ht he
  rw [midTag, midTag, hk.1, ht.1] at he
  exact (packMid_eq_iff (hk.1.trans ht.1.symm) hk.2 ht.2).mp he

theorem packRoot_injOn (N n : ℕ) :
    Set.InjOn (packRoot 0) {k : RootKey N (Vec n) | Fits 0 N k.2} := by
  intro k hk t ht he
  exact (packRoot_eq_iff hk ht).mp he

theorem midRows_valid (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (xs : List (Record N (Vec n))) (depth : ∀ p ∈ xs, p.inner.length = h + 1) :
    ∀ p ∈ entries (rowRules M order) xs, p.1 ∈ MidDomain N n h := by
  intro p hp
  obtain ⟨⟨r, path, x⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have len := depth _ hm
  cases path with
  | nil => simp at he
  | cons a ds =>
    change some (enter (rowRules M order) r a ds x) = some p at he
    rw [← Option.some.inj he]
    have hd : ds.length = h := Nat.succ.inj len
    exact ⟨hd, fits_vectorKey M order (Nat.succ_le_succ hd.le) N x⟩

end Domains

section Tree

variable {L : Type*} [AddCommGroup L]
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (compat : ∀ z i, e z (order i) = b z i)

include compat in
theorem rowRules_eq : rowRules M order = CircleTree.rules e M b order := by
  have he : vectorKey M order = (CircleTree.rules e M b order).key :=
    funext fun j => funext (vectorKey_eq_rules e M b order compat j)
  unfold rowRules
  rw [he]
  rfl

include compat in
/-- Grouping a fixed-depth list by its scalar reproduces the exact list
of signed arrivals at the queried middle key, including duplicates. -/
theorem midRows_atKey (xs : List (Record N (Vec n))) (r a : Digit N)
    (ds : List (Digit N)) (x : Vec n) (depth : ∀ p ∈ xs, p.inner.length = ds.length + 1) :
    atKey (midCode M order r a ds x) (midRows M order xs) =
      atKey (enter (CircleTree.rules e M b order) r a ds x).1
        (entries (CircleTree.rules e M b order) xs) := by
  rw [← rowRules_eq e M b order compat]
  exact atKey_retag (midTag_injOn N n ds.length)
    (k := (enter (rowRules M order) r a ds x).1)
    ⟨rfl, fits_vectorKey M order le_rfl N x⟩ _ (midRows_valid M order xs depth)

include compat in
/-- The scalar-keyed middle run emits precisely the tagged upstream layer
pairs, with identical left/right orientation and chronological order. -/
theorem midPairs_exact (xs : List (Record N (Vec n)))
    (depth : ∀ p ∈ xs, p.inner.length = h + 1) :
    midPairs M order xs =
      (layerPairs (CircleTree.rules e M b order) xs).map (retag midTag) := by
  rw [← rowRules_eq e M b order compat, midPairs, middleTick_eq]
  exact (run_retag middleStep (midTag_injOn N n h) _ (midRows_valid M order xs depth)
    (fun _ => .vacant) (fun _ => .vacant) (fun _ _ => rfl)).1

theorem rootRows_eq (xs : List (Record N (Vec n))) :
    rootRows xs = (xs.map (direct (CircleTree.rules e M b order))).map (retag (packRoot 0)) := by
  rw [List.map_map]
  rfl

theorem rootRows_valid (xs : List (Record N (Vec n))) :
    ∀ p ∈ xs.map (direct (CircleTree.rules e M b order)), Fits 0 N p.1.2 := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact fits_parity 0 N q.value

theorem rootRows_atKey (xs : List (Record N (Vec n))) (q : Record N (Vec n)) :
    atKey (directCode q) (rootRows xs) =
      atKey (direct (CircleTree.rules e M b order) q).1
        (xs.map (direct (CircleTree.rules e M b order))) := by
  rw [rootRows_eq e M b order]
  exact atKey_retag (packRoot_injOn N n) (k := (direct (CircleTree.rules e M b order) q).1)
    (fits_parity 0 N q.value) _ (rootRows_valid e M b order xs)

/-- The entire ordered root burst stream is preserved, with the new scalar
as its only tag. This specialization does not need compatibility. -/
theorem rootPairs_exact (xs : List (Record N (Vec n))) :
    rootPairs xs =
      (run (keyed (root id)) (fun _ => empty)
        (xs.map (direct (CircleTree.rules e M b order)))).2.map (retag (packRoot 0)) := by
  rw [rootPairs, rootRows_eq e M b order]
  exact (run_retag (root id) (packRoot_injOn N n) _ (rootRows_valid e M b order xs)
    (fun _ => empty) (fun _ => empty) (fun _ _ => rfl)).1

/-- Specialize the upstream layer decomposition to the scalar root reference. -/
theorem rootPairs_layers (xs : List (Record N (Vec n)))
    (depth : ∀ p ∈ xs, p.inner.length = h) :
    let R := CircleTree.rules e M b order
    rootPairs (layers R h xs) = (run (push R id) initial xs).2.map (retag (packRoot 0)) := by
  intro R
  rw [online_eq_layers R h xs depth]
  exact rootPairs_exact e M b order _

end Tree

section Inventory

open LinftySVP.Algorithm (addressBits)

variable {J : ℕ}

/-- Count the separate root digit in the depth budget. This sharper bound
also holds for a ragged list when only the widths are of interest. -/
theorem midRows_width_four (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (xs : List (Record (4^J) (Vec n))) (depth : ∀ p ∈ xs, p.inner.length + 1 ≤ J) :
    ∀ p ∈ midRows M order xs, addressBits p.1 ≤ (J + n) * (2*J + 1) := by
  intro p hp
  obtain ⟨event, hevent, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨r, path, x⟩, hm, he⟩ := List.mem_filterMap.mp hevent
  have len := depth _ hm
  cases path with
  | nil => simp at he
  | cons a ds =>
    change some (enter (rowRules M order) r a ds x) = some event at he
    rw [← Option.some.inj he]
    change ds.length + 2 ≤ J at len
    change addressBits (midCode M order r a ds x) ≤ _
    have hw := midCode_width M order r a ds x
    rw [fieldBits_four (show ds.length + 1 ≤ J by omega)] at hw
    exact hw.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right len n))

theorem rootRows_width_four (xs : List (Record (4^J) (Vec n))) :
    ∀ p ∈ rootRows xs, addressBits p.1 ≤ (1 + n) * (2*J + 1) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact rootCode_four q.rootDigit.1 q.value

/-- For the actual slot inventory, the depth hypothesis follows from the
slot representation. Any list of slots, including any inspected prefix,
therefore has the stated width and scalar matching behavior. -/
theorem slot_layer {L : Type*} [AddCommGroup L]
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (compat : ∀ z i, e z (order i) = b z i) {original D : ℕ}
    (val : CircleTree.Slots original n d (D+2) → Vec n)
    (ids : List (CircleTree.Slots original n d (D+2))) :
    let xs := ids.map (BinaryHist.slotRecord val)
    (∀ p ∈ midRows M order xs, addressBits p.1 ≤ (D + 2 + n) * (2*(D+2) + 1)) ∧
    midPairs M order xs = (layerPairs (CircleTree.rules e M b order) xs).map (retag midTag) := by
  intro xs
  have depth : ∀ p ∈ xs, p.inner.length = D+1 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact BinaryHist.slot_depth val i
  exact ⟨midRows_width_four M order xs (fun p hp => (congrArg Nat.succ (depth p hp)).le),
    midPairs_exact e M b order compat xs depth⟩

end Inventory

end CVPRelease.RouteKey
