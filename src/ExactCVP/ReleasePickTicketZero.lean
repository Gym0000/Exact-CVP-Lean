import ExactCVP.ReleasePickTicketSpace

/-! # Empty buffers and single-ticket tables -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open Weights.Pure (total firstAccepted drawBits first word)
variable {n base src r : ℕ} {w : Window} {m : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n}

/-- No attempts still pay for the total read, width computation and final test. -/
theorem no_attempts {x : Weights.FlatTape (total A) 0} (pos : 0 < total A)
    (b : Bounds w base n src 0 (total A)) (e : Entry m base src A i₀ x) :
    ∃ z, Ticket.Path w writes pickText m z (18 + 7 * Nat.clog 2 (total A))
        [(base+(n-1), (total A : ℤ))] ∧
      z 215 = (i₀.val : ℤ) ∧ z 216 = 1 ∧ Entry z base src A i₀ x := by
  obtain ⟨z, f, out⟩ := pick_path pos b e
  have clock : ticks A x = 18 + 7 * Nat.clog 2 (total A) := by
    simp only [ticks, loopTicks, used, Nat.zero_mul, firstAccepted, extraTicks]
    omega
  rw [clock] at f
  exact ⟨z, f, out.answer, out.status, out.toEntry⟩

theorem first_unit {x : Weights.Tape (total A) (r+1)} (one : total A = 1) :
    word (x first) = 0 ∧ used (total A) x = 1 ∧
    firstAccepted (total A) x = some ⟨0, by omega⟩ := by
  have top := Weights.word_lt (x first)
  have small : (2 : ℕ) ^ Nat.clog 2 (total A) = 1 := by rw [one]; decide
  rw [small] at top
  have zero : word (x first) = 0 := by rw [Weights.Pure.word_eq]; omega
  have valid : word (x first) < total A := by omega
  rw [used, firstAccepted, ite_eq_left valid, dite_eq_left valid]
  exact ⟨zero, rfl, congrArg some (Fin.ext zero)⟩

/-- The zero-width first attempt succeeds. Its ticket is zero, and the
only loads after preparation are the strict binary probes for ticket zero. -/
theorem unit_total {x : Weights.FlatTape (total A) (r+1)} (one : total A = 1)
    (b : Bounds w base n src (r+1) (total A)) (e : Entry m base src A i₀ x) :
    ∃ z, Ticket.Path w writes pickText m z (36 + Ticket.ticks (Weights.cumulative A) 0)
        ((base+(n-1), 1) :: Lookup.probes base A 0) ∧
      z 215 = ((Weights.Pure.ticket A ⟨0, by omega⟩).val : ℤ) ∧
      z 216 = 0 ∧ Entry z base src A i₀ x := by
  obtain ⟨z, f, out⟩ := pick_path (by omega) b e
  obtain ⟨_, count, hit⟩ := first_unit (x := Weights.blocks x) one
  have width : Nat.clog 2 (total A) = 0 := by rw [one]; decide
  have none : stream (total A) src (Weights.blocks x) = [] := by
    have h := stream_addresses (T := total A) src (Weights.blocks x)
    have len : used (total A) (Weights.blocks x) * Nat.clog 2 (total A) = 0 := by rw [count, width]
    rw [len] at h
    exact List.map_eq_nil_iff.mp h
  have clock : ticks A x = 36 + Ticket.ticks (Weights.cumulative A) 0 := by
    rw [ticks, loopTicks, count, hit, extraTicks, width]
    dsimp only
    omega
  rw [clock, reads, loopReads, none, hit, searchReads, List.nil_append,
    show (total A : ℤ) = 1 by omega] at f
  have ans := out.answer
  have status := out.status
  rw [drawBits, Weights.Pure.draw, hit] at ans
  rw [hit] at status
  exact ⟨z, f, ans, status, out.toEntry⟩

namespace Boundary

/-- Input installation over arbitrary, possibly dirty caller memory. -/
noncomputable def mount (m : Memory) (base n r src i₀ : ℕ) : Memory :=
  ((((m.update 210 base).update 211 n).update 212 r).update 213 src).update 214 i₀

def singletonMass : Fin 3 → ℕ := ![0,1,0]

noncomputable def unitInput (m : Memory) (r : ℕ) : Memory :=
  mount (((m.update 258 0).update 259 1).update 260 1) 258 3 r 0 0

def emptyTape (r : ℕ) : Weights.FlatTape (total singletonMass) r := fun _ => false

theorem unit_entry (m : Memory) (r : ℕ) :
    Entry (unitInput m r) 258 0 singletonMass 0 (emptyTape r) := by
  have cum : Weights.cumulative singletonMass = ![0,1,1] := by
    funext i
    fin_cases i <;> decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [unitInput, mount, Finsupp.update_apply]
  · simp [unitInput, mount, Finsupp.update_apply]
  · intro i
    rw [cum]
    fin_cases i <;> simp [unitInput, mount, Finsupp.update_apply]
  · simp [unitInput, mount, Finsupp.update_apply]
  · simp [unitInput, mount, Finsupp.update_apply]
  · simp [unitInput, mount, Finsupp.update_apply]
  · apply Draw.tagged_ofFn_iff.mpr
    intro i
    exact Fin.elim0 (Fin.cast (show r * Nat.clog 2 (total singletonMass) = 0 from Nat.mul_zero r) i)

theorem empty_bounds (r : ℕ) :
    Bounds (window 258 3 0 r (total singletonMass)) 258 3 0 r (total singletonMass) := by
  refine ⟨?_, fun i _ => high_out (by omega), ?_, ?_, ?_, le_max_left .., le_max_right ..⟩
  · exact lt_of_lt_of_le (by decide : 256 < 258) (le_max_left ..)
  · intro j hj
    rw [show Nat.clog 2 (total singletonMass) = 0 by decide, Nat.mul_zero] at hj
    omega
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)

/-- With zero attempts the fallback can be a zero-weight row. -/
theorem empty_failure (m : Memory) :
    ∃ z, Ticket.Path (window 258 3 0 0 1) writes pickText (unitInput m 0) z 18 [(260,1)] ∧
      z 215 = 0 ∧ z 216 = 1 := by
  obtain ⟨z, f, ans, status, _⟩ := no_attempts (by decide) (empty_bounds 0) (unit_entry m 0)
  exact ⟨z, f, ans, status⟩

/-- No tape reads even with an arbitrarily large positive attempt limit. -/
theorem empty_success (m : Memory) (r : ℕ) :
    ∃ z, Ticket.Path (window 258 3 0 (r+1) 1) writes pickText (unitInput m (r+1)) z 68
        [(260,1), (259,1), (258,0)] ∧ z 215 = 1 ∧ z 216 = 0 := by
  obtain ⟨z, f, ans, status, _⟩ := unit_total (by decide) (empty_bounds (r+1)) (unit_entry m (r+1))
  have cum : Weights.cumulative singletonMass = ![0,1,1] := by
    funext i
    fin_cases i <;> decide
  unfold Lookup.probes at f
  rw [cum] at f
  exact ⟨z, f, ans, status⟩

end Boundary

#print axioms no_attempts
#print axioms unit_total
#print axioms Boundary.empty_failure
#print axioms Boundary.empty_success

end CVPRelease.PickTicket
