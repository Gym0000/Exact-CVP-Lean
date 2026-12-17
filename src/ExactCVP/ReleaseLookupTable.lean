import ExactCVP.ReleaseLookupSpec

/-! Persistent facts established by preprocessing, and their consequences for register 20. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

variable {N b p q t : ℕ} {A : Fin N → ℕ} {m u : Memory} {w : Window}

/-- Both arrays and their bounds. No register contents are part of this invariant. -/
structure Table (w : Window) (p q b : ℕ) (A : Fin N → ℕ) (m : Memory) : Prop where
  nonempty : 0 < N
  layout : Prefix.Layout w p q N
  bounded : ∀ i, A i < 2^b
  width : b + addressBits N ≤ w.width
  source : WordsAt m p (Prefix.encode (List.ofFn A))
  cells : ∀ i : Fin N, m (q+i.val) = (Weights.cumulative A i : ℤ)

/-- After the shuffle the base and length are reusable across queries.
The previous ticket, answer, control word and scratch are unrestricted. -/
structure Resident (w : Window) (p q b : ℕ) (A : Fin N → ℕ) (m : Memory) : Prop
    extends Table w p q b A m where
  ptr : m 200 = (q : ℤ)
  len : m 201 = (N : ℤ)

/-- The same memory contains the table, the old input and the actual search answer. -/
structure Result (w : Window) (p q b : ℕ) (A : Fin N → ℕ) (t : ℕ) (u : Memory) : Prop
    extends Resident w p q b A u where
  supplied : u 203 = (t : ℤ)
  ticketReg : u 202 = (t : ℤ)
  answer : u 20 = (Ticket.index (Weights.cumulative A) t : ℤ)
  closed : u 22 = 0

theorem table_of_prefix (hne : 0 < N) (h : Prefix.Layout w p q N)
    (bounded : ∀ i, A i < 2^b) (width : b + addressBits N ≤ w.width)
    (r : Prefix.PrefixResult m p q (List.ofFn A) u) : Table w p q b A u :=
  ⟨hne, h, bounded, width, r.source, cell_eq r⟩

namespace Table

variable (r : Table w p q b A m)
include r

theorem input (i : Fin N) : m (p+i.val) = (A i : ℤ) := by
  rw [wordsAt_get r.source i.val (by simp)]
  simp [Prefix.encode]

theorem output : WordsAt m q (Prefix.encode (Prefix.cumulative (List.ofFn A))) := by
  intro j
  let i : Fin N := ⟨j.val, by simpa only [Prefix.length_encode, Prefix.length_cumulative,
    List.length_ofFn] using j.isLt⟩
  have h := r.cells i
  rw [← mass_through] at h
  rw [List.get_eq_getElem]
  simpa only [Prefix.encode, List.getElem_map, Prefix.cumulative_get,
    Int.ofNat_eq_natCast, Prefix.mass, i] using h

theorem last : m (q+(N-1)) = (Weights.total A : ℤ) := by
  rw [← total_eq A r.nonempty]
  exact r.cells ⟨N-1, by have := r.nonempty; omega⟩

theorem data_bits (i : Fin N) :
    bits (m (p+i.val)) ≤ b ∧ bits (m (q+i.val)) ≤ b + addressBits N := by
  rw [r.input, r.cells]
  exact ⟨Nat.size_le.mpr (r.bounded i), cumulative_bits r.bounded i⟩

theorem bounds (paid : bits (t : ℤ) ≤ w.width) :
    Ticket.Bounds w q (Weights.cumulative A) t :=
  Ticket.Bounds.of_high r.nonempty (lt_trans (by decide) r.layout.dst) r.layout.writeEnd
    paid (fun i => (cumulative_bits r.bounded i).trans r.width)

/-- Only agreement on the two arrays is needed to transport the invariant. -/
theorem preserve (src : ∀ i : Fin N, u (p+i.val) = m (p+i.val))
    (dst : ∀ i : Fin N, u (q+i.val) = m (q+i.val)) : Table w p q b A u := by
  refine { r with source := ?_, cells := fun i => (dst i).trans (r.cells i) }
  intro i
  exact (src ⟨i.val, by simpa only [Prefix.length_encode, List.length_ofFn] using i.isLt⟩).trans
    (r.source i)

end Table

theorem Resident.entry (r : Resident w p q b A m) (reg : m 202 = (t : ℤ)) :
    Ticket.Entry m q (Weights.cumulative A) t :=
  ⟨r.ptr, r.len, reg, r.cells⟩

/-- The caller can supply the next input through 203 without any other initialization. -/
theorem Resident.withTicket (r : Resident w p q b A m) (next : ℕ) :
    Resident w p q b A (m.update 203 (next : ℤ)) := by
  have hp := r.layout.src
  have hq := r.layout.dst
  refine ⟨r.toTable.preserve ?_ ?_, ?_, ?_⟩
  · intro i
    simp [Finsupp.update_apply, show p+i.val ≠ 203 by omega]
  · intro i
    simp [Finsupp.update_apply, show q+i.val ≠ 203 by omega]
  · simp [Finsupp.update_apply, r.ptr]
  · simp [Finsupp.update_apply, r.len]

namespace Result

variable (r : Result w p q b A t u)
include r

theorem searchResult : Ticket.Result u q (Weights.cumulative A) t r.nonempty :=
  Ticket.result_of_answer r.nonempty (sorted A) (r.toResident.entry r.ticketReg) r.answer

theorem ticket (ht : t < Weights.total A) :
    u 20 = ((Weights.ticket A ⟨t, ht⟩).val : ℤ) := by
  rw [r.answer, index_ticket A ht]

theorem pure_ticket (ht : t < Weights.Pure.total A) :
    u 20 = ((Weights.Pure.ticket A ⟨t, ht⟩).val : ℤ) := by
  rw [r.answer, index_pure A ht]

theorem miss : u 20 = (N : ℤ) ↔ Weights.total A ≤ t := by
  rw [r.answer, Int.ofNat_inj, index_miss A r.nonempty]

theorem occurs (i : Fin N) :
    u 20 = (i.val : ℤ) ↔ Weights.prefixMass A i ≤ t ∧ t < Weights.cumulative A i := by
  rw [r.answer, Int.ofNat_inj, index_iff]

theorem cut (i : Fin N) : u 20 ≤ (i.val : ℤ) ↔ (t : ℤ) < u (q+i.val) := by
  rw [r.cells, Int.ofNat_lt]
  exact r.searchResult.cut i

theorem skip_zero (i : Fin N) (hz : A i = 0) : u 20 ≠ (i.val : ℤ) :=
  r.searchResult.skip_zero i ((weight_eq A i).trans hz)

/-- All positions from the first through the last equal cumulative value
lie strictly below the answer once that value is reached. -/
theorem plateau (i j : Fin N) (eq : Weights.cumulative A i = Weights.cumulative A j)
    (reached : Weights.cumulative A i ≤ t) : (j.val : ℤ) < u 20 := by
  rw [← not_le, r.searchResult.cut, ← eq]
  exact not_lt.mpr reached

theorem all_zero (zero : ∀ i, A i = 0) : u 20 = (N : ℤ) := by
  apply r.miss.mpr
  simp [Weights.total_eq_sum, zero]

theorem answer_bits : bits (u 20) ≤ addressBits N := by
  rw [r.answer]
  exact Nat.size_le_size (Ticket.index_le ..)

end Result

end CVPRelease.Lookup
