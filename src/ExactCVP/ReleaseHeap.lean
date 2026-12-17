import ExactCVP.ReleaseGuest
import ExactCVP.ReleaseHeapCost
import ExactCVP.ReleaseHeapPrefix

/-!
# Sparse guest journal release

* `appendWrite_spec` and `pop_spec` describe the two writes in either direction.
* `drain_suffix` and `drain_telescope` account for any number of consumed slots.
* `release_spec` combines full cleanup with a linear bound on pointer charges.
* `retainOutput_spec` and `retainOutput_buffer` give the validated output variant.

The loop arguments contain counts and memory. Only the specifications mention
the chronological list. Charges here measure the recorded pointer potential,
not execution time for any particular instruction sequence.
-/

namespace CVPRelease.Heap

open LinftySVP.Algorithm Guest

variable {F a : ℕ} {g m u : Memory} {xs : List ℕ}

/-- An immediate pop removes the new slot and zeros the destination.
In particular, a duplicate does not restore its previous value. -/
theorem pop_appendWrite (h : Image F g xs m) (a : ℕ) (v : ℤ) :
    pop F xs.length (appendWrite F xs m a v) = m.update (data F a) 0 := by
  rw [pop_eq, journal_last (appendWrite_image h a v), Int.toNat_natCast, appendWrite,
    Finsupp.update_comm _ (slot_data_ne F xs.length a), Finsupp.update_idem,
    Finsupp.update_idem, Finsupp.update_comm _ (data_slot_ne F a xs.length)]
  have he : m.update (slot F xs.length) 0 = m := by
    exact (congrArg (m.update (slot F xs.length)) (journal_out h le_rfl).symm).trans
      (Finsupp.update_self _ _)
  rw [he]

/-- Complete release, with accounting for every recorded destination. -/
theorem release_spec (h : Image F g xs m) :
    Clean F (popAll F xs.length m) ∧ Frame F m (popAll F xs.length m) ∧
    space (popAll F xs.length m) ≤ space m ∧
    drainCharge F 0 0 xs.length m = logBits F xs ∧
    logBits F xs ≤ (xs.map (fun i => addressBits F + addressBits i + 2)).sum :=
  ⟨popAll_clean h, popAll_frame h, drain_space_le F 0 0 xs.length m,
    popAll_charge h, logBits_le F xs⟩

/-- A clean bank is uniquely determined by the host cells below its base. -/
theorem popAll_eq_of_low (h : Image F g xs m) (hc : Clean F u)
    (hlow : ∀ i < F, m i = u i) : popAll F xs.length m = u := by
  ext i
  rcases lt_or_ge i F with hi | hi
  · exact (popAll_low h i hi).trans (hlow i hi)
  · rw [popAll_clean h i hi, hc i hi]

/-- A caller update is still present after cleanup, including updates to
cells outside the range protected by `Frame`. -/
theorem popAll_update_low (h : Image F g xs m) (ha : a < F) (v : ℤ) :
    popAll F xs.length (m.update a v) = (popAll F xs.length m).update a v := by
  apply popAll_eq_of_low (image_update_low h ha v) (clean_update_low (popAll_clean h) ha v)
  intro i hi
  simp only [Finsupp.update_apply, popAll_low h i hi]

/-- Full cleanup is insensitive to the last write, even if the destination
already occurred or its new value is zero. -/
theorem popAll_appendWrite (h : Image F g xs m) (a : ℕ) (v : ℤ) :
    popAll F (xs.length + 1) (appendWrite F xs m a v) = popAll F xs.length m := by
  have hw := appendWrite_image h a v
  have he := popAll_eq_of_low hw (popAll_clean h) fun i hi =>
    (appendWrite_low F xs m a v i hi).trans (popAll_low h i hi).symm
  simpa only [List.length_append, List.length_singleton] using he

/-- Even with arbitrary nonzero guest scratch words, retaining an empty
buffer produces precisely the same bank as full cleanup. -/
theorem retainOutput_zero (h : Image F g xs m) (hz : g 0 = 0) :
    retainOutput F xs.length m = popAll F xs.length m := by
  rw [retainOutput, h.values, hz, Int.toNat_zero]
  obtain ⟨hr, hl, _⟩ := drain_complete (pending_of_image h (slot F 0))
  symm
  apply popAll_eq_of_low h _ (fun i hi => (hl i hi).symm)
  intro p hp
  rcases partition F p hp with he | he
  · rw [he, hr.values]
    split
    · rename_i hi
      rw [Nat.eq_zero_of_le_zero (data_lt_slot.mp hi), hz]
    · rfl
  · rw [he, hr.journal]

end CVPRelease.Heap
