import ExactCVP.ReleaseHeapDrain

/-!
# Relating cleanup charges to the sparse bank

Each charged address can be read from its own slot in the original image.
Even a zero pointer consumes an iteration, though it occupies no sparse cell.
-/

namespace CVPRelease.Heap

open LinftySVP.Algorithm Guest

variable {F cut j : ℕ} {g m : Memory} {xs : List ℕ}

theorem Pending.journal_get (h : Pending F cut g xs m) (hj : j < xs.length) :
    m (slot F j) = (data F xs[j] : ℤ) := by
  rw [h.journal, List.getElem?_eq_getElem hj]
  rfl

/-- The total is the sum of the real stored widths with one unit per pop. -/
theorem logBits_eq_journal (h : Pending F cut g xs m) :
    logBits F xs = ∑ j ∈ Finset.range xs.length, (bits (m (slot F j)) + 1) := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold logBits
  conv_lhs => rw [← List.ofFn_get xs, List.map_ofFn, Fin.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.journal_get i.isLt]
  rfl

/-- The current charge of a full traversal can also be evaluated before
cleanup. Repeated destinations contribute separately at distinct slots. -/
theorem drainCharge_eq_journal (h : Image F g xs m) (cut : ℕ) :
    drainCharge F cut 0 xs.length m =
      ∑ j ∈ Finset.range xs.length, (bits (m (slot F j)) + 1) :=
  (drain_complete (pending_of_image h cut)).2.2.trans
    (logBits_eq_journal (pending_of_image h cut))

/-- For indirect writes the source pointer is charged at its actual signed
width, including the case of a negative integer converted to address zero. -/
theorem logBits_indirect_le (F : ℕ) (xs : List ℕ) (z : ℤ) :
    logBits F (xs ++ [z.toNat]) ≤ logBits F xs + addressBits F + bits z + 2 := by
  have := pointer_bits_bound z
  exact (logBits_snoc_le F xs z.toNat).trans (by omega)

private theorem slot_sum (F n : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range n, f (slot F j) =
      ∑ p ∈ (Finset.range n).image (slot F), f p :=
  (Finset.sum_image fun _ _ _ _ he => slot_eq_slot.mp he).symm

/-- The sparse space pays for all address bits. Only the iteration count
needs an additive allowance when some pointers can be zero. -/
theorem logBits_le_space_add_length (h : Image F g xs m) :
    logBits F xs ≤ space m + xs.length := by
  rw [logBits_eq_journal (pending_of_image h 0), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  apply Nat.add_le_add_right
  let s := (Finset.range xs.length).image (slot F)
  calc
    _ = ∑ p ∈ s, bits (m p) := slot_sum F xs.length (fun p => bits (m p))
    _ ≤ ∑ p ∈ s ∪ m.support, bits (m p) :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ p ∈ m.support, bits (m p) := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp]
      rfl
    _ ≤ space m := by
      change _ ≤ ∑ p ∈ m.support, (addressBits p + bits (m p) + 1)
      exact Finset.sum_le_sum fun p _ => by omega

/-- For positive bases every active slot is live, so its sparse cell alone
also pays for the extra unit charged per occurrence. -/
theorem logBits_le_space (h : Image F g xs m) (hF : 0 < F) :
    logBits F xs ≤ space m := by
  have hsub : (Finset.range xs.length).image (slot F) ⊆ m.support := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    apply Finsupp.mem_support_iff.mpr
    rw [(pending_of_image h 0).journal_get (Finset.mem_range.mp hj)]
    exact_mod_cast (hF.trans_le (le_data F _)).ne'
  rw [logBits_eq_journal (pending_of_image h 0)]
  calc
    _ = ∑ p ∈ (Finset.range xs.length).image (slot F), (bits (m p) + 1) :=
      slot_sum F xs.length (fun p => bits (m p) + 1)
    _ ≤ ∑ p ∈ m.support, (bits (m p) + 1) := Finset.sum_le_sum_of_subset hsub
    _ ≤ space m := by
      change _ ≤ ∑ p ∈ m.support, (addressBits p + bits (m p) + 1)
      exact Finset.sum_le_sum fun p _ => by omega

end CVPRelease.Heap
