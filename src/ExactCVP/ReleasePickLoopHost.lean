import ExactCVP.ReleasePickLoopRaw
import ExactCVP.ReleasePickLoopDirty

/-! # Installing the fixed fragment inside a host program -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

/-- Relocate the same 110 instructions to any starting PC. -/
def program (base : ℕ) : Program := fragment ctl (lowered text) base

theorem program_length (base : ℕ) : (program base).length = 110 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

/-- This construction also gives nonvacuous placements with an arbitrary
prefix and a live continuation after the search. -/
def host (before after : Program) := before ++ (program before.length ++ after)

theorem host_at (before after : Program) :
    At (host before after) before.length (program before.length) := by
  have h := (At.self (before ++ (program before.length ++ after))).right.left
  rw [Nat.zero_add] at h
  exact h

theorem host_run (before after : Program) {entry : State} (pc : entry.pc = before.length)
    (hn : 0 < n) (sep : Apart d m writes)
    (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n entry.mem) (live : entry.halted = false) :
    ∃ z, run (host before after) (fuel xs s n) entry = PMF.pure z ∧
      z.pc = before.length+110 ∧ z.halted = false ∧ Answer a d p xs s n z.mem ∧
      Placed a d p xs s n (host before after) entry z (before.length+110) := by
  obtain ⟨z, ans, go⟩ := placed hn sep hx hs src live
  have here : At (host before after) entry.pc (program entry.pc) := by
    rw [pc]
    exact host_at before after
  have h := go _ here (before.length+110) (by rw [pc])
  exact ⟨z, h.execution.span.run, by rw [h.execution.pc, text_size, pc],
    h.execution.live, ans, h⟩

/-- A nonzero placement with arbitrary scratch and arbitrary following
instructions. The prefix is never fetched during the call. -/
theorem at_seven (dirty : Memory) (after : Program) :
    let d := strided 300 5 4
    let P := host (List.replicate 7 .halt) after
    ∃ entry z : State, entry.pc = 7 ∧ entry.halted = false ∧
      Source sample d variance 3 entry.mem ∧ (∀ r ∈ writes, entry.mem r = dirty r) ∧
      run P (fuel values varianceValue 3) entry = PMF.pure z ∧
      z.pc = 117 ∧ z.halted = false ∧ WordsAt z.mem 50 [2,4,4,0,↑(8^48 : ℕ)] ∧
      Placed sample d variance values varianceValue 3 P entry z 117 := by
  intro d P
  obtain ⟨u, input, keep⟩ := strided_input (by decide : 256 < 300) (by decide : 0 < 5)
    sample variance 3 dirty
  let entry : State := { LinftySVP.Algorithm.init u with pc := 7 }
  obtain ⟨z, path, pc, live, ans, paid⟩ := host_run (List.replicate 7 .halt) after
    (entry := entry) rfl (by decide) (strided_apart (by decide : 256 < 300) 5 4)
    sample_exact variance_exact input rfl
  refine ⟨entry, z, rfl, rfl, input, keep, path, pc, live, ?_, paid⟩
  rw [← unsorted_words]
  exact ans.words.1

#print axioms program
#print axioms host
#print axioms host_run
#print axioms at_seven

end CVPRelease.PickLoop
