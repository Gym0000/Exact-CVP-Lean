import ExactCVP.ReleaseHeapPop

/-!
# Counted cleanup

The runtime arguments are the base, a physical cutoff, the first slot
index, the number of slots, and memory. The lists in the theorems are
logical witnesses only. The suffix theorem allows cleanup to stop and
resume even when the same destination occurs on both sides of the split.
-/

namespace CVPRelease.Heap

open LinftySVP.Algorithm Guest

variable {F cut a : ℕ} {g m : Memory} {xs ys : List ℕ}

/-- Consume slots in decreasing order, ending with index `start`. -/
def drain (F cut start : ℕ) : ℕ → Memory → Memory
  | 0, m => m
  | n + 1, m => drain F cut start n (popAt F cut (start + n) m)

/-- Sum the actual pointer charges, reading each pointer in the memory
present at that iteration. No charge is recovered by inspecting a ghost list. -/
def drainCharge (F cut start : ℕ) : ℕ → Memory → ℕ
  | 0, _ => 0
  | n + 1, m => popCharge F (start + n) m +
      drainCharge F cut start n (popAt F cut (start + n) m)

theorem drain_space_le (F cut start n : ℕ) (m : Memory) :
    space (drain F cut start n m) ≤ space m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih => exact (ih _).trans (popAt_space_le F cut (start + n) m)

/-- A batch can be split without changing which memory each pop reads. -/
theorem drain_add (F cut start n k : ℕ) (m : Memory) :
    drain F cut start (n + k) m =
      drain F cut start n (drain F cut (start + n) k m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, drain, ih]
    simp only [drain, Nat.add_assoc]

theorem drainCharge_add (F cut start n k : ℕ) (m : Memory) :
    drainCharge F cut start (n + k) m =
      drainCharge F cut (start + n) k m +
        drainCharge F cut start n (drain F cut (start + n) k m) := by
  induction k generalizing m with
  | zero => simp [drain, drainCharge]
  | succ k ih =>
    rw [Nat.add_succ, drainCharge, ih]
    simp only [drainCharge, drain, Nat.add_assoc]

theorem popGuest_apply (F cut : ℕ) (g : Memory) (a i : ℕ) :
    popGuest F cut g a i = if cut ≤ data F i ∧ i = a then 0 else g i := by
  rw [popGuest_eq]
  by_cases he : i = a
  · subst i
    split <;> simp_all [Finsupp.update_apply]
  · split <;> simp [Finsupp.update_apply, he]

/-- Exact suffix semantics, including unprotected duplicates in the prefix.
All cells below the base agree, even in the temporary register range. -/
theorem drain_suffix (h : Pending F cut g (xs ++ ys) m) :
    (∃ g', Pending F cut g' xs (drain F cut xs.length ys.length m) ∧
      ∀ i, g' i = if cut ≤ data F i ∧ i ∈ ys then 0 else g i) ∧
    (∀ i < F, drain F cut xs.length ys.length m i = m i) ∧
    drainCharge F cut xs.length ys.length m = logBits F ys := by
  induction ys using List.reverseRecOn generalizing g m with
  | nil =>
    rw [List.append_nil] at h
    exact ⟨⟨g, h, fun i => by simp⟩, fun _ _ => rfl, rfl⟩
  | append_singleton ys a ih =>
    rw [← List.append_assoc] at h
    obtain ⟨⟨g', hg', hval⟩, hlow, hcharge⟩ := ih h.popAt_image
    simp only [List.length_append, List.length_cons, List.length_nil] at hval hg' hlow hcharge ⊢
    rw [drain, drainCharge]
    refine ⟨⟨g', hg', ?_⟩, ?_, ?_⟩
    · intro i
      simp only [hval, popGuest_apply, List.mem_append, List.mem_singleton]
      split_ifs <;> grind
    · intro i hi
      exact (hlow i hi).trans (by simpa only [List.length_append] using h.popAt_low i hi)
    · have he := h.destination_last
      rw [List.length_append] at he
      rw [hcharge, popCharge, he, logBits_snoc, Nat.add_comm]

/-- The charge already paid plus the potential still pending is invariant. -/
theorem drain_telescope (h : Pending F cut g (xs ++ ys) m) :
    drainCharge F cut xs.length ys.length m + logBits F xs = logBits F (xs ++ ys) := by
  rw [(drain_suffix h).2.2, logBits_append, Nat.add_comm]

/-- No journal entries remain. Only data strictly below the cutoff survive. -/
structure Released (F cut : ℕ) (g m : Memory) : Prop where
  values : ∀ i, m (data F i) = if data F i < cut then g i else 0
  journal : ∀ j, m (slot F j) = 0

/-- Completion is also valid when restarting from a partially drained bank. -/
theorem drain_complete (h : Pending F cut g xs m) :
    Released F cut g (drain F cut 0 xs.length m) ∧
    (∀ i < F, drain F cut 0 xs.length m i = m i) ∧
    drainCharge F cut 0 xs.length m = logBits F xs := by
  obtain ⟨⟨g', hg', hval⟩, hlow, hcharge⟩ :=
    drain_suffix (xs := []) (ys := xs) h
  rw [List.length_nil] at hg'
  refine ⟨⟨?_, ?_⟩, hlow, hcharge⟩
  · intro i
    rw [hg'.values]
    split
    · rename_i hi
      simp [hval, Nat.not_le.mpr hi]
    · rename_i hi
      by_contra hn
      exact List.not_mem_nil (hg'.covered i (Nat.le_of_not_lt hi) hn)
  · intro j
    rw [hg'.journal]
    simp

theorem Released.clean (h : Released F 0 g m) : Clean F m := by
  intro i hi
  rcases partition F i hi with he | he
  · rw [he, h.values]
    simp
  · rw [he, h.journal]

/-- Erase all recorded destinations by reading the last `n` slots down to zero. -/
def popAll (F n : ℕ) (m : Memory) : Memory := drain F 0 0 n m

@[simp] theorem popAll_zero (F : ℕ) (m : Memory) : popAll F 0 m = m := rfl

theorem popAll_succ (F n : ℕ) (m : Memory) :
    popAll F (n + 1) m = popAll F n (pop F n m) := by
  simp only [popAll, drain, Nat.zero_add, pop]

theorem popAll_low (h : Image F g xs m) : ∀ i < F, popAll F xs.length m i = m i :=
  (drain_complete (pending_of_image h 0)).2.1

theorem popAll_clean (h : Image F g xs m) : Clean F (popAll F xs.length m) :=
  (drain_complete (pending_of_image h 0)).1.clean

theorem popAll_frame (h : Image F g xs m) : Frame F m (popAll F xs.length m) :=
  frame_of_low (popAll_low h)

theorem popAll_spec (h : Image F g xs m) :
    Clean F (popAll F xs.length m) ∧ Frame F m (popAll F xs.length m) :=
  ⟨popAll_clean h, popAll_frame h⟩

theorem popAll_charge (h : Image F g xs m) :
    drainCharge F 0 0 xs.length m = logBits F xs :=
  (drain_complete (pending_of_image h 0)).2.2

end CVPRelease.Heap
