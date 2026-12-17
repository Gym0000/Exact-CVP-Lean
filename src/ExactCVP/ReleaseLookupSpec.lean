import ExactCVP.ReleasePrefix
import ExactCVP.ReleaseTicket
import ExactCVP.ReleaseWeights

/-!
# From stored partial sums to categorical tickets

A cumulative word is inclusive. The binary search and both weight scans
therefore use exactly the same half-open interval, including on a plateau.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

variable {N b p q t : ℕ} {A : Fin N → ℕ} {m u : Memory}

/-- The sum strictly to the left of a cell agrees with the finite-index sum. -/
theorem mass_before (A : Fin N → ℕ) (i : Fin N) :
    Prefix.mass (List.ofFn A) i.val = Weights.prefixMass A i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [Weights.prefix_zero]
    | succ i =>
      rw [Weights.prefix_succ, ← ih]
      simp only [Prefix.mass, List.ofFn_succ, Fin.val_succ, List.take_succ_cons, List.sum_cons]

/-- The inclusive sum stored at the physical offset of a finite index. -/
theorem mass_through (A : Fin N → ℕ) (i : Fin N) :
    Prefix.mass (List.ofFn A) (i.val+1) = Weights.cumulative A i := by
  rw [Prefix.mass_succ (by simp), mass_before, Weights.cumulative]
  simp

theorem sum_eq (A : Fin N → ℕ) : (List.ofFn A).sum = Weights.total A := by
  induction N with
  | zero => simp [Weights.total]
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Weights.total, ih]

theorem cell_eq (r : Prefix.PrefixResult m p q (List.ofFn A) u) (i : Fin N) :
    u (q+i.val) = (Weights.cumulative A i : ℤ) := by
  rw [← mass_through]
  exact r.cell (by simp)

theorem sorted (A : Fin N → ℕ) : Monotone (Weights.cumulative A) := by
  intro i j h
  rw [← mass_through, ← mass_through]
  exact Prefix.mass_mono _ (Nat.succ_le_succ h)

theorem total_eq (A : Fin N → ℕ) (hne : 0 < N) :
    Ticket.total (Weights.cumulative A) hne = Weights.total A := by
  rw [Ticket.total, ← mass_through, ← sum_eq]
  simp only [Prefix.mass, Nat.sub_add_cancel hne]
  rw [List.take_of_length_le (by simp)]

theorem before_eq (A : Fin N → ℕ) (i : Fin N) :
    Ticket.before (Weights.cumulative A) i = Weights.prefixMass A i := by
  rw [Ticket.before, ← mass_before]
  split
  next h => rw [← mass_through]; simp [Nat.sub_add_cancel h]
  next h => simp [Nat.eq_zero_of_not_pos h]

theorem weight_eq (A : Fin N → ℕ) (i : Fin N) :
    Ticket.mass (Weights.cumulative A) i = A i := by
  rw [Ticket.mass, before_eq, Weights.cumulative, Nat.add_sub_cancel_left]

theorem index_iff (A : Fin N → ℕ) (t : ℕ) (i : Fin N) :
    Ticket.index (Weights.cumulative A) t = i.val ↔
      Weights.prefixMass A i ≤ t ∧ t < Weights.cumulative A i := by
  rw [Ticket.occurrence (sorted A), before_eq]

theorem index_ticket (A : Fin N → ℕ) (ht : t < Weights.total A) :
    Ticket.index (Weights.cumulative A) t = (Weights.ticket A ⟨t, ht⟩).val :=
  (index_iff A t _).mpr ((Weights.ticket_eq_iff A ⟨t, ht⟩ _).mp rfl)

theorem index_pure (A : Fin N → ℕ) (ht : t < Weights.Pure.total A) :
    Ticket.index (Weights.cumulative A) t = (Weights.Pure.ticket A ⟨t, ht⟩).val := by
  rw [Weights.Pure.ticket_eq]
  exact index_ticket A (ht.trans_eq (Weights.Pure.total_eq A))

theorem index_miss (A : Fin N → ℕ) (hne : 0 < N) (t : ℕ) :
    Ticket.index (Weights.cumulative A) t = N ↔ Weights.total A ≤ t := by
  rw [Ticket.sentinel (sorted A) hne, total_eq]

theorem bounded_list (bounded : ∀ i, A i < 2^b) :
    ∀ a ∈ List.ofFn A, a < 2^b := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact bounded i

/-- Sum growth depends on the entry count, independently of the two base addresses. -/
theorem cumulative_bits (bounded : ∀ i, A i < 2^b) (i : Fin N) :
    bits (Weights.cumulative A i : ℤ) ≤ b + addressBits N := by
  rw [← mass_through]
  simpa only [List.length_ofFn] using Prefix.mass_bits (bounded_list bounded) (i.val+1)

theorem total_bits (bounded : ∀ i, A i < 2^b) :
    bits (Weights.total A : ℤ) ≤ b + addressBits N := by
  rw [← sum_eq]
  simpa only [List.length_ofFn] using Prefix.total_bits (bounded_list bounded)

theorem valid_ticket_bits (bounded : ∀ i, A i < 2^b) (ht : t < Weights.total A) :
    bits (t : ℤ) ≤ b + addressBits N :=
  (Nat.size_le_size ht.le).trans (total_bits bounded)

end CVPRelease.Lookup
