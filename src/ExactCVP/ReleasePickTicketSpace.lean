import ExactCVP.ReleasePickTicketRelocate

/-! # Sparse storage and real charges for the same placed execution -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open LinftySVP.WordRAM.Compiler
open Weights.Pure (total firstAccepted drawBits word)
variable {n base src r T : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n} {x : Weights.FlatTape (total A) r}
variable {P : Program} {s z v : State}

theorem writes_card : writes.card = 16 := by decide

/-- An exact price expression for the window. The second argument is the limit
on code addresses, including the return PC. -/
def unitCost (w : Window) (L : ℕ) :=
  let a := addressBits (max w.hi L)
  1 + 3 * a + Nat.pow (w.width + a + 3) 2

theorem unitCost_eq (w : Window) (L : ℕ) : w.unit L = unitCost w L := rfl

theorem window_width (base n src r T : ℕ) :
    dataWidth (window base n src r T) =
      max T.size r.size + addressBits (max 258 (max (base+n) (src+r*Nat.clog 2 T))) + 2 := rfl

/-- A word brought in by a load is priced using the exact trace, since the
generic instruction bound for loads only charges the pointer. -/
private theorem word_step {i : Instr} {cells d : ℕ} (ok : allowed i = true)
    (bound : InstructionBounds cells d m i)
    (loaded : ∀ dst ptr, i = .load dst ptr → bits (m (m ptr).toNat) ≤ d) (pc a : ℕ) :
    (i.exec pc m).2 a = m a ∨ bits ((i.exec pc m).2 a) ≤ d+1 := by
  have upd (r : ℕ) (v : ℤ) (hv : bits v ≤ d+1) :
      (m.update r v) a = m a ∨ bits ((m.update r v) a) ≤ d+1 := by
    by_cases e : a = r
    · right
      simpa [e] using hv
    · left
      simp [Finsupp.update_apply, e]
  cases i with
  | const r v => exact upd r v (Nat.le_succ_of_le bound.2)
  | add r l b => exact upd r _ (bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2)
  | sub r l b => exact upd r _ (bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2)
  | ediv r l b =>
    have div : bits (m l / m b) ≤ bits (m l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    exact upd r _ (Nat.le_succ_of_le (div.trans bound.2.2.2.1))
  | load r p => exact upd r _ (Nat.le_succ_of_le (loaded r p rfl))
  | jmpPos => exact Or.inl rfl
  | _ => cases ok

namespace Execution

variable (f : Execution w P s z base src A i₀ x)
include f

/-- A changed word fits within the data bound plus one carry bit.
No bound is placed on a register until its first write. -/
theorem changed {q : ℕ → State} {ops : ℕ → Instr}
    (tr : GaussRAM.PriceTrace P s z (ticks A x) q ops)
    (j : ℕ) (hj : j ≤ ticks A x) (a : ℕ) :
    (q j).mem a = s.mem a ∨ bits ((q j).mem a) ≤ dataWidth w + 1 := by
  induction j with
  | zero => rw [tr.start]; exact Or.inl rfl
  | succ j ih =>
    have support := tr.support (show j ≤ ticks A x by omega)
    obtain ⟨live, i, fetch, ok, bound⟩ := f.priced j hj (q j) support
    obtain rfl := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
    have small (dst ptr : ℕ) (eq : ops j = .load dst ptr) :
        bits ((q j).mem ((q j).mem ptr).toNat) ≤ dataWidth w := by
      apply reads_bits f.bounds (x := x) (a := ((q j).mem ptr).toNat)
      exact (f.loads ..).mp ⟨j, hj, q j, support, live, dst, ptr, by rw [fetch, eq], rfl, rfl⟩
    rw [tr.next j hj]
    rcases word_step ok bound small (q j).pc a with same | fit
    · exact (ih (by omega)).imp (fun h => same.trans h)
        (fun h => (congrArg bits same).trans_le h)
    · exact Or.inr fit

/-- Sparse storage is bounded at every instruction boundary. -/
theorem storage {j : ℕ} (hj : j ≤ ticks A x) (hv : v ∈ (run P j s).support) :
    space v.mem ≤ space s.mem + 16 * (dataWidth w + 11) := by
  obtain ⟨q, ops, tr⟩ := f.priced.trace f.toPlaced.returned
  rw [tr.path j hj] at hv
  obtain rfl : v = q j := (PMF.mem_support_pure_iff _ _).mp hv
  rw [← writes_card]
  apply ExpLoop.space_changes (d := dataWidth w + 1)
  intro a
  by_cases hit : a ∈ writes
  · rcases f.changed tr j hj a with same | small
    · exact Or.inl same
    · refine Or.inr ⟨hit, ?_, small⟩
      rw [mem_writes] at hit
      exact Nat.size_le_size (show a ≤ 256 by omega)
  · exact Or.inl (f.toPlaced.during hj (tr.support hj) a hit)

theorem peak : z.peak ≤ max s.peak (space s.mem + 16 * (dataWidth w + 11)) := by
  obtain ⟨q, ops, tr⟩ := f.priced.trace f.toPlaced.returned
  suffices ∀ j ≤ ticks A x,
      (q j).peak ≤ max s.peak (space s.mem + 16 * (dataWidth w + 11)) by
    rw [← tr.finish]
    exact this _ le_rfl
  intro j hj
  induction j with
  | zero => rw [tr.start]; exact le_max_left ..
  | succ j ih =>
    have current := f.storage hj (tr.support hj)
    rw [tr.next j hj] at current ⊢
    exact max_le (ih (by omega)) (current.trans (le_max_right ..))

theorem charge :
    (∃ q ops, GaussRAM.PriceTrace P s z (ticks A x) q ops ∧
      z.time = s.time + ∑ j ∈ Finset.range (ticks A x), instructionCost (q j).mem (ops j)) ∧
    z.time ≤ s.time + unitCost w (s.pc+74) * ticks A x ∧
    z.time ≤ s.time + unitCost w (s.pc+74) * budget n (total A) r := by
  obtain ⟨q, ops, tr⟩ := f.priced.trace f.toPlaced.returned
  exact ⟨⟨q, ops, tr, tr.time⟩, (f.span (s.pc+74) le_rfl).time,
    (f.toPlaced.charged (L := s.pc+74) le_rfl).2⟩

end Execution

#print axioms writes_card
#print axioms Execution.changed
#print axioms Execution.storage
#print axioms Execution.peak
#print axioms Execution.charge

end CVPRelease.PickTicket
