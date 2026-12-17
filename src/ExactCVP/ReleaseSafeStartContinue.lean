import ExactCVP.ReleaseSafeStartPublic

/-!
# Composing the selected physical continuation

The false arm has a two-instruction jump over the true arm. The general
entry contract stops before either arm. These rules also handle returning
arms and charge the additional jump on the path that really executes it.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open RSA.RAM.Lib.Build (Trace)

variable {m n k j : ℕ} {P : Program} {s z v : State} {B : Basis m n}
  {t : Fin m → ℚ} {c : Schedule} {yes no : Text} {w : Window} {E : Finset ℕ} {u : Memory}

def joinTicks (on : Bool) (j : ℕ) := if on then j else j + 2

/-- Execution from the selected arm through the common live return. -/
structure Continued (w : Window) (E : Finset ℕ) (P : Program) (s z : State)
    (endAddr k : ℕ) : Prop where
  span : Span w endAddr P s z k
  writes : WritePrefix P s k E
  pc : z.pc = endAddr
  live : z.halted = false

theorem Continued.frame {endAddr : ℕ} (h : Continued w E P s z endAddr k) :
    SameOutside E s.mem z.mem := h.writes.frame k le_rfl z (by rw [h.span.run]; simp)

namespace Entry

variable (h : Entry P s z c B t yes no k)
include h

theorem bridge :
    At P (s.pc+178+(lowered no).size) [.const ctl 1, .jmpPos ctl (endPC s.pc yes no)] := by
  have parts := h.place.right
  rw [Input.code_length] at parts
  have whole := parts.right
  rw [move_length] at whole
  have test : At P (s.pc+177)
      (fragment ctl (.ifPos 30 (lowered yes) (lowered no)) (s.pc+177)) := whole.second.second
  have between := (LinftySVP.Algorithm.Structured.Returning.if_parts test).2.2.1
  rw [show s.pc+177+(lowered no).size+3+(lowered yes).size = endPC s.pc yes no by
    unfold endPC; omega] at between
  exact between

/-- Splice in the chosen Text with an exact clock, even at nonzero placement. -/
theorem then_trace (room : ctl < w.hi)
    (f : Trace w E (if Regime.main c n then yes else no) z.mem u j) :
    ∃ v, Continued w (insert ctl E) P z v (endPC s.pc yes no) (joinTicks (Regime.main c n) j) ∧
      v.mem = (if Regime.main c n then u else u.update 256 1) := by
  obtain ⟨x, mem, pc, live, path⟩ := f.steps z rfl
  have wr := writePrefix_mono (f.writes P z rfl h.live h.here) (Finset.subset_insert ctl E)
  have paid := path P h.live h.here (endPC s.pc yes no)
  have pz := h.pc
  unfold armPC at pz
  by_cases pass : Regime.main c n = true
  · rw [ite_eq_left pass] at pz pc paid
    have endpoint : x.pc = endPC s.pc yes no := by unfold endPC; omega
    rw [joinTicks, ite_eq_left pass, ite_eq_left pass]
    exact ⟨x, ⟨paid (by omega), wr, endpoint, live h.live⟩, mem⟩
  · rw [ite_eq_right pass] at pz pc paid
    have first := paid (by unfold endPC; omega)
    have back : At P x.pc [.const ctl 1, .jmpPos ctl (endPC s.pc yes no)] := by
      rw [pc, pz]
      exact h.bridge
    have last := Steps.transferSpan (live h.live) back le_rfl room
    rw [joinTicks, ite_eq_right pass, ite_eq_right pass]
    refine ⟨_, ⟨first.join last, writePrefix_append first.run wr
      (Trace.edge (live h.live) back (Finset.mem_insert_self ..)), ?_, rfl⟩, ?_⟩
    · exact LinftySVP.Algorithm.Structured.transfer_pc ..
    · rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]
      rfl

/-- Only the selected arm needs a library certificate. Its precondition is
checked in the state reached from the raw input, including all saved data. -/
theorem then_runs {post : Memory → Prop} (room : ctl < w.hi)
    (f : Runs w (if Regime.main c n then yes else no) z.mem j E
      (fun u => post ((if Regime.main c n then u else u.update 256 1)))) :
    ∃ d v, d ≤ joinTicks (Regime.main c n) j ∧
      Continued w (insert ctl E) P z v (endPC s.pc yes no) d ∧
      run P (k+d) s = PMF.pure v ∧ post v.mem ∧
      WritePrefix P s (k+d) (Finset.range (free (cvpBits B t).length m n) ∪ insert ctl E) ∧
      ∀ fuel, run P (k+d+fuel) s = run P fuel v := by
  obtain ⟨a, l, steps, cost, value, frame, pre⟩ := f
  obtain ⟨v, path, mem⟩ := h.then_trace room (E := E) ⟨steps, frame, pre⟩
  have law := (h.resume _).trans path.span.run
  exact ⟨_, v, by unfold joinTicks; split <;> omega, path, law, mem.symm ▸ value,
    writePrefix_append h.law (writePrefix_mono h.writes Finset.subset_union_left)
      (writePrefix_mono path.writes Finset.subset_union_right), Input.continue_run law⟩

end Entry
end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.joinTicks
#print axioms CVPRelease.SafeStart.Entry.bridge
#print axioms CVPRelease.SafeStart.Entry.then_trace
#print axioms CVPRelease.SafeStart.Entry.then_runs
