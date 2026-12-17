import ExactCVP.ReleaseHeapBits

/-!
# Popping a sparse guest journal

The argument `j` is the index of the slot to consume, i.e. the length
*after* this pop. A physical cutoff of zero erases all data. A positive
cutoff protects data strictly below it, but never protects a journal cell.
-/

namespace CVPRelease.Heap

open LinftySVP.Algorithm Guest

variable {F cut a j : ℕ} {g m : Memory} {xs : List ℕ}

/-- Executable specialization of a zero update to natural-number addresses. -/
def clear (m : Memory) (p : ℕ) : Memory where
  support := m.support.erase p
  toFun i := if i = p then 0 else m i
  mem_support_toFun i := by
    by_cases h : i = p
    · simp [h]
    · simp [h]

theorem clear_eq_update (m : Memory) (p : ℕ) : clear m p = m.update p 0 := by
  ext i
  exact (Finsupp.update_apply m p 0 i).symm

/-- Read the stored destination before erasing its slot. -/
def popAt (F cut j : ℕ) (m : Memory) : Memory :=
  let p := destination F j m
  clear (if p < cut then m else clear m p) (slot F j)

/-- Unconditionally erase the pointed-to word and then the journal cell. -/
def pop (F j : ℕ) (m : Memory) : Memory := popAt F 0 j m

theorem popAt_eq (F cut j : ℕ) (m : Memory) :
    popAt F cut j m =
      (if destination F j m < cut then m else m.update (destination F j m) 0).update
        (slot F j) 0 := by
  simp only [popAt, clear_eq_update]

theorem pop_eq (F j : ℕ) (m : Memory) :
    pop F j m = (m.update (m (slot F j)).toNat 0).update (slot F j) 0 := by
  simp [pop, popAt_eq, destination]

theorem popAt_space_le (F cut j : ℕ) (m : Memory) : space (popAt F cut j m) ≤ space m := by
  rw [popAt_eq]
  apply (space_update_zero_le _ _).trans
  split
  · exact le_rfl
  · exact space_update_zero_le _ _

/-- During partial cleanup only the unprotected nonzero words need witnesses
in the remaining journal. The values still describe the entire data bank. -/
structure Pending (F cut : ℕ) (g : Memory) (xs : List ℕ) (m : Memory) : Prop where
  values : ∀ i, m (data F i) = g i
  journal : ∀ i, m (slot F i) = (xs[i]?.map fun b => (data F b : ℤ)).getD 0
  covered : ∀ i, cut ≤ data F i → g i ≠ 0 → i ∈ xs

theorem pending_of_image (h : Image F g xs m) (cut : ℕ) : Pending F cut g xs m :=
  ⟨h.values, h.journal, fun i _ => h.covered i⟩

theorem Pending.image (h : Pending F 0 g xs m) : Image F g xs m :=
  ⟨h.values, h.journal, fun i => h.covered i (Nat.zero_le _)⟩

theorem Pending.update_low (h : Pending F cut g xs m) (ha : a < F) (v : ℤ) :
    Pending F cut g xs (m.update a v) where
  values i := by
    rw [Finsupp.update_apply, ite_eq_right (ha.trans_le (le_data F i)).ne', h.values]
  journal i := by
    rw [Finsupp.update_apply, ite_eq_right (ha.trans_le (le_slot F i)).ne', h.journal]
  covered := h.covered

theorem Pending.destination_last (h : Pending F cut g (xs ++ [a]) m) :
    destination F xs.length m = data F a := by
  rw [destination, h.journal]
  simp

/-- The same conditional zero write on the logical guest. -/
def popGuest (F cut : ℕ) (g : Memory) (a : ℕ) : Memory :=
  if data F a < cut then g else clear g a

theorem popGuest_eq (F cut : ℕ) (g : Memory) (a : ℕ) :
    popGuest F cut g a = if data F a < cut then g else g.update a 0 := by
  rw [popGuest, clear_eq_update]

theorem popGuest_protected (g : Memory) (a : ℕ) (hj : data F j < cut) :
    popGuest F cut g a j = g j := by
  rw [popGuest_eq]
  split
  · rfl
  · rename_i hn
    rw [Finsupp.update_apply, ite_eq_right (show j ≠ a from fun he => hn (he ▸ hj))]

/-- No earlier value is restored on a repeated address. Its earlier log
entries can remain even after its value has become zero. -/
theorem Pending.popAt_image (h : Pending F cut g (xs ++ [a]) m) :
    Pending F cut (popGuest F cut g a) xs (popAt F cut xs.length m) where
  values i := by
    rw [popAt_eq, h.destination_last, Finsupp.update_apply,
      ite_eq_right (data_slot_ne F i xs.length), popGuest_eq]
    split <;> simp only [Finsupp.update_apply, data_eq_data, h.values]
  journal i := by
    rw [popAt_eq, h.destination_last]
    simp only [Finsupp.update_apply, slot_eq_slot]
    have he : (if data F a < cut then m else m.update (data F a) 0) (slot F i) =
        m (slot F i) := by
      split
      · rfl
      · rw [Finsupp.update_apply, ite_eq_right (slot_data_ne F i a)]
    rw [he]
    rcases lt_trichotomy i xs.length with hi | rfl | hi
    · rw [ite_eq_right hi.ne, h.journal, List.getElem?_append_left hi]
    · simp
    · rw [ite_eq_right hi.ne', h.journal, List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none hi.le]
  covered i hi hn := by
    rw [popGuest_eq] at hn
    by_cases he : i = a
    · subst i
      simp [Nat.not_lt.mpr hi] at hn
    · have hg : g i ≠ 0 := by
        split at hn
        · exact hn
        · rwa [Finsupp.update_apply, ite_eq_right he] at hn
      simpa [he] using h.covered i hi hg

theorem Pending.popAt_low (h : Pending F cut g (xs ++ [a]) m) (i : ℕ) (hi : i < F) :
    popAt F cut xs.length m i = m i := by
  rw [popAt_eq, h.destination_last, Finsupp.update_apply,
    ite_eq_right (hi.trans_le (le_slot F xs.length)).ne]
  split
  · rfl
  · rw [Finsupp.update_apply, ite_eq_right (hi.trans_le (le_data F a)).ne]

theorem pop_image (h : Image F g (xs ++ [a]) m) :
    Image F (g.update a 0) xs (pop F xs.length m) := by
  simpa only [pop, popGuest_eq, Nat.not_lt_zero, ite_false] using
    (pending_of_image h 0).popAt_image.image

theorem pop_frame (h : Image F g (xs ++ [a]) m) : Frame F m (pop F xs.length m) :=
  frame_of_low (pending_of_image h 0).popAt_low

theorem pop_spec (h : Image F g (xs ++ [a]) m) :
    Image F (g.update a 0) xs (pop F xs.length m) ∧ Frame F m (pop F xs.length m) :=
  ⟨pop_image h, pop_frame h⟩

end CVPRelease.Heap
