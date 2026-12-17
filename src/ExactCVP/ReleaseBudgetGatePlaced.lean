import ExactCVP.ReleaseBudgetGateCost

/-! Arbitrary caller programs, with the physical read and write bounds. -/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {w : Window} {d : Request} {m : Memory} {B p t : ℕ}
    {P : Program} {s : State}

/-- A successful call can touch the word at p. The other path uses
only the bank, including its compiler control cell at 256. -/
def endpoint (pass : Bool) (p : ℕ) := if pass then p+1 else 257

private theorem shrink (r : Room w d.n B)
    (count : d.pass = true → Measured w B m p t) :
    let hi := endpoint d.pass p
    hi ≤ w.hi ∧ Room (localWindow d.n B hi) d.n B ∧
    (d.pass = true → Measured (localWindow d.n B hi) B m p t) := by
  intro hi
  cases e : d.pass with
  | false =>
    have eq : hi = 257 := by simp [hi, endpoint, e]
    exact ⟨eq ▸ r.bank, ⟨by change 256 < hi; omega, le_rfl⟩, by simp⟩
  | true =>
    have eq : hi = p+1 := by simp [hi, endpoint, e]
    have c := count e
    have high := c.high
    refine ⟨eq ▸ c.low, ⟨by change 256 < hi; omega, le_rfl⟩, fun _ => ?_⟩
    exact ⟨c.toCountAt, high, by change p < hi; omega, c.width⟩

/-- First gate at any PC, before the group counting step. -/
theorem first_placed (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput s.mem)
    (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered firstGate) s.pc)) :
    Execution w firstGate P s d.n B 257 (firstTicks d.n) firstWrites d.Ready := by
  apply execute r r.bank (by unfold firstTicks; omega) live placed
  exact first_run ⟨by change 256 < 257; decide, le_rfl⟩ fit i

/-- Second gate at its own PC, after the caller has supplied the measurement. -/
theorem second_placed (r : Room w d.n B) (fit : d.Fits B) (i : d.Ready s.mem)
    (count : d.pass = true → Measured w B s.mem p t)
    (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered secondGate) s.pc)) :
    Execution w secondGate P s d.n B (endpoint d.pass p) (secondTicks d.n)
      secondWrites (d.Result t) := by
  obtain ⟨le, space, data⟩ := shrink r count
  exact execute r le (by unfold secondTicks; omega) live placed (second_run space fit i data)

/-- Complete arbitrary-placement certificate for simultaneous inputs. -/
theorem gate_placed (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput s.mem)
    (count : d.pass = true → Measured w B s.mem p t)
    (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered gate) s.pc)) :
    Execution w gate P s d.n B (endpoint d.pass p) (ticks d.n) writes (d.Result t) := by
  obtain ⟨le, space, data⟩ := shrink r count
  exact execute r le (ticks_eq d.n).le live placed (gate_run space fit i data)

/-- If the fixed part alone is too big, both bits are zero. No word above
256 participates in any instruction of this very run. Neither a count nor
its address is an input hypothesis, and the time bound is independent of both. -/
theorem reject_without_read (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput s.mem)
    (excess : d.cap < d.total) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered gate) s.pc)) :
    ∃ (k : ℕ) (z : State), Steps w gate s.mem z.mem k ∧ k ≤ firstTicks d.n + 4 ∧
      z.mem 210 = 0 ∧ z.mem 211 = 0 ∧ d.AtInput z.mem ∧
      (∀ tasks, d.Result tasks z.mem) ∧ SameOutside writes s.mem z.mem ∧
      PrefixIn gate s.mem k writes ∧ z.pc = s.pc + (lowered gate).size ∧
      z.halted = false ∧ run P k s = PMF.pure z ∧ Span w z.pc P s z k ∧
      WritePrefix P s k writes ∧
      (∀ a, 256 < a → AtSteps P k s (fun mem op => a ∉ memoryAddresses mem op)) ∧
      z.time ≤ s.time + timeBound d.n B (addressBits 257) (addressBits z.pc) := by
  have fail : d.pass = false := Bool.eq_false_iff.mpr (fun h => excess.not_ge (d.pass_iff.mp h))
  have rr : Room (localWindow d.n B 257) d.n B := ⟨by change 256 < 257; decide, le_rfl⟩
  have both : Runs (localWindow d.n B 257) gate s.mem (firstTicks d.n + 4) writes
      (fun u => u 210 = 0 ∧ u 211 = 0 ∧ ∀ tasks, d.Result tasks u) := by
    apply (first_run rr fit i).seq
    intro u _ ret
    have off : u 210 = 0 := by simp [ret.bit, fail]
    apply (skipTiles_run rr.bank off).result
    intro y fr hy
    have ry := ret.frame fr
    refine ⟨by simp [ry.bit, fail], hy, fun tasks => ⟨ry, ?_⟩⟩
    simp [Request.answer_of_fail fail, hy]
  obtain ⟨k, z, path, le, ⟨off, no, all⟩, fr, pre, pc, running, span, wp, access, cost⟩ :=
    execute r r.bank (by unfold firstTicks; omega) live placed both
  exact ⟨k, z, path, le, off, no, (all 0).toAtInput, all, fr, pre, pc, running, span.run,
    span, wp, fun _ high => access.excludes high, cost⟩

#print axioms first_placed
#print axioms second_placed
#print axioms gate_placed
#print axioms reject_without_read

end CVPRelease.BudgetGate
