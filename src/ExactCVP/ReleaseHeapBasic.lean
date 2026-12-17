import ExactCVP.ReleaseGuest

/-!
# The sparse guest bank

The only separation used here is the interleaving of data and journal cells
above the base. The host may change any cell below the base. Repeated writes
and writes of zero always consume a journal position.
-/

namespace CVPRelease.Heap

open LinftySVP.Algorithm Guest

variable {F a b j k : ℕ} {g m u : Memory} {xs : List ℕ}

theorem le_data (F a : ℕ) : F ≤ data F a := Nat.le_add_right _ _

theorem le_slot (F j : ℕ) : F ≤ slot F j := by
  unfold slot
  omega

@[simp] theorem data_eq_data : data F a = data F b ↔ a = b := by
  unfold data
  omega

@[simp] theorem slot_eq_slot : slot F j = slot F k ↔ j = k := by
  unfold slot
  omega

theorem slot_data_ne (F j a : ℕ) : slot F j ≠ data F a := (data_slot_ne F a j).symm

/-- Unrestricted agreement below the base implies the caller's frame. -/
theorem frame_of_low (h : ∀ i < F, u i = m i) : Frame F m u :=
  fun i hi _ => h i hi

/-- Agreement on the whole bank permits arbitrary changes to host cells. -/
theorem image_of_agree (h : Image F g xs m) (hu : ∀ i ≥ F, u i = m i) :
    Image F g xs u where
  values i := (hu _ (le_data F i)).trans (h.values i)
  journal i := (hu _ (le_slot F i)).trans (h.journal i)
  covered := h.covered

theorem image_update_low (h : Image F g xs m) (ha : a < F) (v : ℤ) :
    Image F g xs (m.update a v) := by
  apply image_of_agree h
  intro i hi
  rw [Finsupp.update_apply, ite_eq_right (by omega)]

theorem clean_update_low (h : Clean F m) (ha : a < F) (v : ℤ) :
    Clean F (m.update a v) := by
  intro i hi
  rw [Finsupp.update_apply, ite_eq_right (by omega), h i hi]

/-- A shared host write preserves the relation even on a protected cell. -/
theorem frame_update_both (h : Frame F m u) (a : ℕ) (v : ℤ) :
    Frame F (m.update a v) (u.update a v) := by
  intro i hi hreg
  simp only [Finsupp.update_apply, h i hi hreg]

/-- Updating one of the caller-exempt registers also preserves the frame. -/
theorem frame_update_scratch (h : Frame F m u) (ha : 220 ≤ a) (hb : a < 240) (v : ℤ) :
    Frame F m (u.update a v) := by
  intro i hi hreg
  rw [Finsupp.update_apply, ite_eq_right (by omega), h i hi hreg]

theorem clean_of_empty (h : Image F g [] m) : Clean F m := by
  intro i hi
  rcases partition F i hi with he | he
  · rw [he, h.values]
    by_contra hn
    exact List.not_mem_nil (h.covered _ hn)
  · rw [he, h.journal]
    simp

/-- Lookups past the end also matter when shrinking or extending the journal. -/
theorem journal_out (h : Image F g xs m) (hj : xs.length ≤ j) :
    m (slot F j) = 0 := by
  rw [h.journal, List.getElem?_eq_none hj]
  rfl

theorem journal_last (h : Image F g (xs ++ [a]) m) :
    m (slot F xs.length) = (data F a : ℤ) := by
  rw [h.journal]
  simp

theorem appendWrite_low (F : ℕ) (xs : List ℕ) (m : Memory) (a : ℕ) (v : ℤ)
    (i : ℕ) (hi : i < F) : appendWrite F xs m a v i = m i := by
  have hd := le_data F a
  have hs := le_slot F xs.length
  rw [appendWrite, Finsupp.update_apply, ite_eq_right (by omega),
    Finsupp.update_apply, ite_eq_right (by omega)]

theorem appendWrite_frame (F : ℕ) (xs : List ℕ) (m : Memory) (a : ℕ) (v : ℤ) :
    Frame F m (appendWrite F xs m a v) :=
  frame_of_low (appendWrite_low F xs m a v)

/-- The new slot contains an address even when the new value is zero. -/
theorem appendWrite_image (h : Image F g xs m) (a : ℕ) (v : ℤ) :
    Image F (g.update a v) (xs ++ [a]) (appendWrite F xs m a v) where
  values i := by
    simp only [appendWrite, Finsupp.update_apply, ite_eq_right (data_slot_ne F i xs.length),
      data_eq_data, h.values]
  journal i := by
    simp only [appendWrite, Finsupp.update_apply, slot_eq_slot,
      ite_eq_right (slot_data_ne F i a)]
    rcases lt_trichotomy i xs.length with hi | rfl | hi
    · rw [ite_eq_right hi.ne, h.journal, List.getElem?_append_left hi]
    · simp
    · rw [ite_eq_right hi.ne', journal_out h hi.le, List.getElem?_eq_none (by simp; omega)]
      rfl
  covered i hn := by
    by_cases hi : i = a
    · simp [hi]
    · rw [Finsupp.update_apply, ite_eq_right hi] at hn
      exact List.mem_append_left _ (h.covered i hn)

theorem appendWrite_spec (h : Image F g xs m) (a : ℕ) (v : ℤ) :
    Image F (g.update a v) (xs ++ [a]) (appendWrite F xs m a v) ∧
      Frame F m (appendWrite F xs m a v) :=
  ⟨appendWrite_image h a v, appendWrite_frame F xs m a v⟩

/-! ## Live support and tagged output -/

theorem support_subset (h : Image F g xs m) : g.support ⊆ xs.toFinset := by
  intro i hi
  exact List.mem_toFinset.mpr (h.covered i (Finsupp.mem_support_iff.mp hi))

theorem support_card_le (h : Image F g xs m) : g.support.card ≤ xs.length :=
  (Finset.card_le_card (support_subset h)).trans (List.toFinset_card_le xs)

theorem tag_mem_support (hw : WellFormedBuffer g) (hi : a < (g 0).toNat) :
    1 + a ∈ g.support := by
  apply Finsupp.mem_support_iff.mpr
  rcases hw.2 ⟨a, hi⟩ with h | h <;> simp [h]

/-- Only the tags are counted. No condition on words beyond the buffer is needed. -/
theorem output_le_support (hw : WellFormedBuffer g) : (g 0).toNat ≤ g.support.card := by
  have h : (Finset.range (g 0).toNat).card ≤ g.support.card := by
    apply Finset.card_le_card_of_injOn (fun i => 1 + i)
    · intro i hi
      exact tag_mem_support hw (Finset.mem_range.mp hi)
    · intro i _ j _ hij
      exact Nat.add_left_cancel hij
  rwa [Finset.card_range] at h

theorem output_length_le (h : Image F g xs m) (hw : WellFormedBuffer g) :
    (g 0).toNat ≤ xs.length :=
  (output_le_support hw).trans (support_card_le h)

theorem readBits_length_le (h : Image F g xs m) (hw : WellFormedBuffer g) :
    (readBits g).length ≤ xs.length := by
  simpa only [readBits, List.length_ofFn] using output_length_le h hw

end CVPRelease.Heap
