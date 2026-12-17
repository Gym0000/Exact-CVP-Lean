import ExactCVP.ReleaseHeapDrain

/-!
# Preserving an output buffer

The physical cutoff is the slot immediately after the last retained data
cell. Only the destination comparison uses this cutoff. All journal slots,
including those interleaved with live data, are still cleared.
-/

namespace CVPRelease.Heap

open LinftySVP.Algorithm Guest

variable {F a len : ℕ} {g m : Memory} {xs : List ℕ}

@[simp] theorem data_lt_slot : data F a < slot F len ↔ a ≤ len := by
  unfold data slot
  omega

/-- Keep the header and data through logical address `len`, inclusive. -/
def popKeep (F len j : ℕ) (m : Memory) : Memory :=
  popAt F (slot F len) j m

/-- Read the destination from the slot. The only decision is a comparison
of physical addresses, so no logical address is needed at runtime. -/
theorem popKeep_eq (F len j : ℕ) (m : Memory) :
    popKeep F len j m =
      (if (m (slot F j)).toNat ≤ data F len then m else
        m.update (m (slot F j)).toNat 0).update (slot F j) 0 := by
  simp only [popKeep, popAt_eq, destination, slot, data, Nat.lt_succ_iff]
  rfl

theorem popKeep_spec (h : Pending F (slot F len) g (xs ++ [a]) m) :
    Pending F (slot F len) (if a ≤ len then g else g.update a 0) xs
      (popKeep F len xs.length m) ∧
    Frame F m (popKeep F len xs.length m) ∧
    popCharge F xs.length m + logBits F xs = logBits F (xs ++ [a]) := by
  refine ⟨?_, frame_of_low h.popAt_low, ?_⟩
  · simpa only [popKeep, popGuest_eq, data_lt_slot] using h.popAt_image
  · rw [popCharge, h.destination_last, logBits_snoc, Nat.add_comm]

/-- A prefix occupies only the indicated data cells. The second field covers
*all* other physical cells in the bank, including holes below the last tag. -/
structure LivePrefix (F len : ℕ) (g m : Memory) : Prop where
  live : ∀ i ≤ len, m (data F i) = g i
  clean : ∀ p ≥ F, (∀ i ≤ len, p ≠ data F i) → m p = 0

theorem Released.livePrefix (h : Released F (slot F len) g m) :
    LivePrefix F len g m where
  live i hi := by rw [h.values, ite_eq_left (data_lt_slot.mpr hi)]
  clean p hp hout := by
    rcases partition F p hp with he | he
    · rw [he, h.values, ite_eq_right]
      exact fun hi => hout _ (data_lt_slot.mp hi) he
    · rw [he, h.journal]

theorem LivePrefix.values (h : LivePrefix F len g m) (i : ℕ) :
    m (data F i) = if i ≤ len then g i else 0 := by
  split
  · exact h.live i ‹_›
  · apply h.clean _ (le_data F i)
    intro j hj
    exact fun he => ‹¬i ≤ len› (data_eq_data.mp he ▸ hj)

theorem LivePrefix.journal (h : LivePrefix F len g m) (j : ℕ) : m (slot F j) = 0 :=
  h.clean _ (le_slot F j) fun i _ => slot_data_ne F j i

theorem LivePrefix.tail_clean (h : LivePrefix F len g m) : Clean (slot F len) m := by
  intro p hp
  apply h.clean p ((le_slot F len).trans hp)
  intro i hi
  exact ((data_lt_slot.mpr hi).trans_le hp).ne'

theorem LivePrefix.update_low (h : LivePrefix F len g m) (ha : a < F) (v : ℤ) :
    LivePrefix F len g (m.update a v) where
  live i hi := by
    rw [Finsupp.update_apply, ite_eq_right (ha.trans_le (le_data F i)).ne', h.live i hi]
  clean p hp hout := by
    rw [Finsupp.update_apply, ite_eq_right (ha.trans_le hp).ne', h.clean p hp hout]

/-- Run the counted cleanup with an explicitly supplied retained length. -/
def keepPrefix (F len n : ℕ) (m : Memory) : Memory :=
  drain F (slot F len) 0 n m

@[simp] theorem keepPrefix_zero (F len : ℕ) (m : Memory) : keepPrefix F len 0 m = m := rfl

theorem keepPrefix_succ (F len n : ℕ) (m : Memory) :
    keepPrefix F len (n + 1) m = keepPrefix F len n (popKeep F len n m) := by
  simp only [keepPrefix, drain, Nat.zero_add, popKeep]

theorem keepPrefix_spec (h : Image F g xs m) (len : ℕ) :
    LivePrefix F len g (keepPrefix F len xs.length m) ∧
    Frame F m (keepPrefix F len xs.length m) ∧
    drainCharge F (slot F len) 0 xs.length m = logBits F xs := by
  obtain ⟨hr, hl, hc⟩ := drain_complete (pending_of_image h (slot F len))
  exact ⟨hr.livePrefix, frame_of_low hl, hc⟩

/-- After validation, fetch the length from the physical guest header once. -/
def retainOutput (F n : ℕ) (m : Memory) : Memory :=
  keepPrefix F (m (data F 0)).toNat n m

theorem retainOutput_spec (h : Image F g xs m) (hw : WellFormedBuffer g) :
    LivePrefix F (g 0).toNat g (retainOutput F xs.length m) ∧
    Frame F m (retainOutput F xs.length m) ∧
    drainCharge F (slot F (g 0).toNat) 0 xs.length m = logBits F xs ∧
    (g 0).toNat ≤ xs.length := by
  rw [retainOutput, h.values]
  obtain ⟨hl, hf, hc⟩ := keepPrefix_spec h (g 0).toNat
  exact ⟨hl, hf, hc, output_length_le h hw⟩

/-- Validation suffices for agreement with the canonical encoding *inside*
the buffer. No constraint on the initial suffix of guest memory is used. -/
theorem loadBits_readBits (hw : WellFormedBuffer g) (i : ℕ) :
    loadBits (readBits g) i = if i ≤ (g 0).toNat then g i else 0 := by
  have hlen : (readBits g).length = (g 0).toNat := List.length_ofFn
  split
  · rename_i hi
    cases i with
    | zero => rw [loadBits_header, hlen, Int.toNat_of_nonneg hw.1]
    | succ j =>
      have hj : j < (g 0).toNat := hi
      have hj' : j < (readBits g).length := hlen.symm ▸ hj
      rw [Nat.add_comm, loadBits_bit (readBits g) ⟨j, hj'⟩]
      rcases hw.2 ⟨j, hj⟩ with htag | htag <;> simp [readBits, htag]
  · rename_i hi
    by_contra hn
    have h := loadBits_support_subset _ (Finsupp.mem_support_iff.mpr hn)
    rw [Finset.mem_range, hlen] at h
    omega

/-- Exact returned representation of the decoded bit string on the data
lane, with no residual journal, and the caller's frame preserved. -/
theorem retainOutput_buffer (h : Image F g xs m) (hw : WellFormedBuffer g) :
    (∀ i, retainOutput F xs.length m (data F i) = loadBits (readBits g) i) ∧
    (∀ j, retainOutput F xs.length m (slot F j) = 0) ∧
    Frame F m (retainOutput F xs.length m) := by
  obtain ⟨hl, hf, _⟩ := retainOutput_spec h hw
  exact ⟨fun i => (hl.values i).trans (loadBits_readBits hw i).symm, hl.journal, hf⟩

end CVPRelease.Heap
