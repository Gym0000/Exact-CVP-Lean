import ExactCVP.ReleaseGuest
import ExactCVP.ReleaseClearLoop

/-!
# Cleanup for the guest ABI

Read the physical journal from right to left. Erasing an occurrence zeros
the data cell at once, even when the same destination occurs earlier.
The remaining prefix still covers every nonzero guest cell.
-/

namespace CVPRelease.Clear

open Guest
open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {F pc n a d : ℕ} {x : List ℕ} {g m : Memory} {P : Program} {s : State}

/-- Physical destination function. Only indices strictly below the length are used. -/
def dest (F : ℕ) (x : List ℕ) (j : ℕ) : ℕ := data F (x[j]?.getD 0)

theorem image_journal (im : Image F g x m) : Journal F x.length (dest F x) m := by
  intro j hj
  refine ⟨?_, Nat.le_add_right _ _, fun i _ => data_slot_ne _ _ _⟩
  simp [im.journal, dest, List.getElem?_eq_getElem hj]

theorem physicalBits_logBits (F : ℕ) (x : List ℕ) :
    physicalBits x.length (dest F x) = logBits F x := by
  induction x using List.reverseRecOn with
  | nil => simp [physicalBits, logBits]
  | append_singleton xs a ih =>
    have first : ∀ j ∈ Finset.range xs.length, dest F (xs ++ [a]) j = dest F xs j := by
      intro j hj
      simp only [dest, List.getElem?_append_left (Finset.mem_range.mp hj)]
    have last : dest F (xs ++ [a]) xs.length = data F a := by
      simp [dest]
    have extend : logBits F (xs ++ [a]) = logBits F xs + (addressBits (data F a) + 1) := by
      simp [logBits]
    rw [extend, ← ih, List.length_append, List.length_singleton, physicalBits,
      Finset.sum_range_succ, last, physicalBits]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by rw [first j hj])

/-- Above the bank only the two actual indirect targets change. -/
theorem eraseOne_read (base : 257 ≤ F) (load : m (slot F n) = (d : ℤ)) (ha : F ≤ a) :
    eraseOne F n m a = if a = slot F n then 0 else if a = d then 0 else m a := by
  simp [eraseOne, Finsupp.update_apply, load, show a ≠ 221 by omega, show a ≠ 223 by omega,
    show a ≠ 225 by omega, show a ≠ 226 by omega]

/-- Removing a repeated write need not restore the previous value. -/
theorem image_pop (base : 257 ≤ F) (im : Image F g (x ++ [a]) m) :
    Image F (g.update a 0) x (eraseOne F x.length m) := by
  have load : m (slot F x.length) = (data F a : ℤ) := by simp [im.journal]
  constructor
  · intro b
    have inj : data F b = data F a ↔ b = a := by unfold data; omega
    rw [eraseOne_read base load (by unfold data; omega), ite_eq_right (data_slot_ne _ _ _)]
    simp only [inj, im.values, Finsupp.update_apply]
  · intro j
    have inj : slot F j = slot F x.length ↔ j = x.length := by unfold slot; omega
    rw [eraseOne_read base load (by unfold slot; omega)]
    simp only [inj,
      ite_eq_right (data_slot_ne F a j).symm, im.journal]
    rcases lt_trichotomy j x.length with lt | eq | gt
    · rw [ite_eq_right lt.ne, List.getElem?_append_left lt]
    · simp [eq]
    · simp [gt.ne', List.getElem?_eq_none (by omega : x.length ≤ j),
        List.getElem?_eq_none (show (x ++ [a]).length ≤ j by simp; omega)]
  · intro b hb
    have ne : b ≠ a := by
      intro eq
      exact hb (by simp [Finsupp.update_apply, eq])
    have nz : g b ≠ 0 := by simpa [Finsupp.update_apply, ne] using hb
    simpa [ne] using im.covered b nz

theorem image_empty_clean (im : Image F g [] m) : Clean F m := by
  intro i hi
  rcases Guest.partition F i hi with eq | eq
  · rw [eq, im.values]
    by_contra nz
    exact List.not_mem_nil (im.covered _ nz)
  · rw [eq, im.journal]
    simp

/-- The list-free memory recursion discharges the complete guest image. -/
theorem erase_clean (base : 257 ≤ F) (im : Image F g x m) :
    Clean F (erase F x.length m) := by
  induction x using List.reverseRecOn generalizing g m with
  | nil => exact image_empty_clean im
  | append_singleton xs a ih =>
    rw [List.length_append, List.length_singleton, erase]
    exact ih (image_pop base im)

/-- One joint budget for fuel and charged elapsed time. -/
def budget (F pc : ℕ) (x : List ℕ) : ℕ :=
  200 * ((x.length + 1) * (1 + addressBits F + addressBits x.length + addressBits pc)
    + logBits F x)

theorem bill_budget (F pc : ℕ) (x : List ℕ) :
    bill F x.length pc (dest F x) ≤ budget F pc x := by
  have h := bill_le F x.length pc (dest F x)
  rw [physicalBits_logBits] at h
  unfold scale at h
  rw [budget, Nat.mul_add]
  omega

/-- A deterministic, returning execution at any placement. The caller need
not initialize scratch registers or bound the words in guest data cells.
The exact time has no dependence on the erased data values. -/
theorem run_clear (base : 257 ≤ F) (live : s.halted = false)
    (start : s.pc = pc) (place : Placed P pc (code pc))
    (regs : Regs F x.length s.mem) (im : Image F g x s.mem) :
    ∃ t : State,
      run P (steps x.length) s = PMF.pure t ∧
      t.halted = false ∧ t.pc = pc + (code pc).length ∧
      t.mem = erase F x.length s.mem ∧
      Frame F s.mem t.mem ∧ Regs F 0 t.mem ∧ Clean F t.mem ∧
      WritePrefix P s (steps x.length) (writes F x.length (dest F x)) ∧
      SameOutside (writes F x.length (dest F x)) s.mem t.mem ∧
      t.time = s.time + bill F x.length pc (dest F x) ∧
      steps x.length ≤ budget F pc x ∧ t.time ≤ s.time + budget F pc x := by
  obtain ⟨t, path, out, mem, rt, same, frame⟩ :=
    run_physical base live place start regs (image_journal im)
  have cost := bill_budget F pc x
  exact ⟨t, path.run_eq, path.live, out, mem, frame, rt, mem.symm ▸ erase_clean base im,
    path.writes, same, path.time, (steps_le_bill ..).trans cost,
    path.time.le.trans (Nat.add_le_add_left cost _)⟩

end CVPRelease.Clear
