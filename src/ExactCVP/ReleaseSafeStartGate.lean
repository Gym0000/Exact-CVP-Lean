import ExactCVP.ReleaseSafeStartPublish

/-!
# Dispatch with a certified live entry into either continuation

The final conditional costs one physical instruction up to the selected
entry. The jump address is priced on both paths. The return transfer of
the false arm belongs to the caller's continuation.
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

variable {m n b : ℕ} {P : Program} {s x z : State} {w : Window} {u : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {c : Schedule} {yes no : Text}

/-- On rank zero even a divisor of zero is harmless. That path only clears
the flag, then transfers to the dispatch instruction. -/
theorem test_exact (room : 256 < w.hi) (wide : Branch.width n c.q ≤ (w.env 0).width)
    (schedule : 0 < n → 100000 ≤ c.q) (rank : u 200 = (n : ℤ)) (q : u 201 = ↑c.q) :
    ∃ v, Branch.Checked Branch.branchText u v (Branch.exactTicks c n) ∧
      Trace w Branch.writes Branch.branchText u v (Branch.exactTicks c n) ∧
      Branch.exactTicks c n ≤ Branch.ticks n ∧ Branch.Result c n v := by
  by_cases hn : 0 < n
  · obtain ⟨v, ok, path, budget, res, frame, pre⟩ :=
      Branch.branch_exact room wide (schedule hn) rank q
    exact ⟨v, ok, ⟨path, frame, pre⟩, budget, res⟩
  obtain rfl : n = 0 := by omega
  have clear : Branch.Checked Branch.clearFlag u (u.update 30 0) 1 :=
    Branch.Checked.atom (.const r[30] 0) (by simp [Named.Op.lower]) ⟨rfl, trivial⟩
  have checked : Branch.Checked Branch.branchText u ((u.update 30 0).update 256 1) 4 :=
    Branch.Checked.no (r := r[200]) rfl (by change ¬0 < u 200; omega) clear
  obtain ⟨path, _, _, frame, pre⟩ := checked.certify (Branch.zero_run room rank)
  have sub : ({30, 256} : Finset ℕ) ⊆ Branch.writes := by
    intro i hi
    simp only [Branch.writes, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton] at *
    omega
  exact ⟨_, checked, ⟨path, frame.mono sub, prefixIn_mono pre sub⟩, by change 4 ≤ 61; decide,
    by simp [Regime.main], fun h => (Nat.lt_irrefl _ h).elim⟩

/-- Run through the final test, without executing the chosen continuation. -/
structure Routed (w : Window) (b : ℕ) (P : Program) (s z : State)
    (c : Schedule) (n : ℕ) (yes no : Text) : Prop where
  span : Span w b P s z (Branch.exactTicks c n + 1)
  live : z.halted = false
  pc : z.pc = if Regime.main c n then s.pc+71+(lowered no).size else s.pc+69
  here : At P z.pc (fragment ctl (lowered (if Regime.main c n then yes else no)) z.pc)
  result : Branch.Result c n z.mem
  cost : Branch.exactTicks c n ≤ Branch.ticks n
  writes : WritePrefix P s (Branch.exactTicks c n + 1) Branch.writes
  safe : Branch.ArithmeticPrefix P s (Branch.exactTicks c n + 1)
  trace : Trace w Branch.writes Branch.branchText s.mem z.mem (Branch.exactTicks c n)

theorem Routed.frame (h : Routed w b P s z c n yes no) : SameOutside Branch.writes s.mem z.mem :=
  h.trace.frame

theorem route_placed (room : 256 < w.hi) (wide : Branch.width n c.q ≤ (w.env 0).width)
    (schedule : 0 < n → 100000 ≤ c.q) (rank : s.mem 200 = (n : ℤ)) (q : s.mem 201 = ↑c.q)
    (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered (Branch.routeText yes no)) s.pc))
    (bound : s.pc + (lowered (Branch.routeText yes no)).size ≤ b) :
    ∃ z, Routed w b P s z c n yes no := by
  obtain ⟨v, ok, path, budget, val⟩ := test_exact room wide schedule rank q
  obtain ⟨x, mem, pc, running, span⟩ := path.steps s rfl
  change s.pc + ((lowered Branch.branchText).size +
    ((lowered yes).size + (lowered no).size + 3)) ≤ b at bound
  have paid := span P live placed.first b (by omega)
  have tail : At P x.pc (fragment ctl (.ifPos 30 (lowered yes) (lowered no)) x.pc) := by
    rw [pc]
    exact placed.second
  obtain ⟨head, fall, _, jump⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts tail
  have word : bits (x.mem 30) ≤ (w.env 0).width := by
    rw [mem]
    exact val.flag_bits.trans (by rw [Branch.width_eq] at wide; omega)
  have guard := Steps.testSpan (w := w) (L := b) (running live) head
    (by omega) (by omega) word
  have first := path.writes P s rfl live placed.first
  have last : WritePrefix P x 1 Branch.writes := Trace.first head (by simp [writeTarget])
  let z := testState 30 (x.pc + (lowered no).size + 3) x
  have zm : z.mem = v := mem
  refine ⟨z, paid.join guard, rfl, ?_, ?_, zm.symm ▸ val, budget,
    writePrefix_append paid.run first last, ?_, zm.symm ▸ path⟩
  · simp only [z, LinftySVP.Algorithm.Structured.testState_pc, mem, val.on_iff, pc, Branch.code_size]
    split <;> omega
  · simp only [z, LinftySVP.Algorithm.Structured.testState_pc, mem, val.on_iff]
    split
    · exact jump
    · exact fall
  · obtain ⟨_, _, _, _, arithmetic⟩ := ok P s rfl live placed.first
    have before : Branch.Path P s x (Branch.exactTicks c n) := ⟨paid.run, arithmetic.valid⟩
    exact (before.join (Branch.Path.test (running live) head rfl)).valid

def gateTicks (c : Schedule) (n : ℕ) := 10 + (Branch.exactTicks c n + 1)
def gateWrites : Finset ℕ := publishWrites ∪ Branch.writes

/-- A common intermediate state connects the register writes to the gate. -/
structure GateRun (b : ℕ) (P : Program) (s z : State) (c : Schedule)
    (B : Basis m n) (t : Fin m → ℚ) (yes no : Text) : Prop where
  stages : ∃ x, Span (inputWindow c B t) b P s x 10 ∧ x.pc = s.pc+10 ∧ x.halted = false ∧
    Trace (inputWindow c B t) publishWrites (publishText c) s.mem x.mem 10 ∧
    WritePrefix P s 10 publishWrites ∧ Prepared c B t x.mem ∧
    Routed (inputWindow c B t) b P x z c n yes no

theorem gate_placed (schedule : 0 < n → 100000 ≤ c.q) (moved : Moved B t s.mem)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered (gate c yes no)) s.pc))
    (bound : s.pc + (lowered (gate c yes no)).size ≤ b) :
    ∃ z, GateRun b P s z c B t yes no := by
  obtain ⟨trace, value⟩ := publish_trace c moved
  obtain ⟨x, mem, pc, running, path⟩ := trace.steps s rfl
  change s.pc + ((lowered (publishText c)).size +
    (lowered (Branch.routeText yes no)).size) ≤ b at bound
  have paid := path P live placed.first b (by omega)
  have wr := trace.writes P s rfl live placed.first
  rw [← mem] at value trace
  have hi : 258 ≤ (inputWindow c B t).hi := (fits_input c B t).high
  obtain ⟨z, h⟩ := route_placed (yes := yes) (no := no) (by omega) (branch_width c B t)
    schedule value.rank value.divisor (running live) (pc ▸ placed.second) (b := b) (by omega)
  exact ⟨z, ⟨x, paid, pc, running live, trace, wr, value, h⟩⟩

namespace GateRun

variable (h : GateRun b P s z c B t yes no)
include h

theorem span : Span (inputWindow c B t) b P s z (gateTicks c n) := by
  obtain ⟨_, first, _, _, _, _, _, last⟩ := h.stages
  exact first.join last.span

theorem writes : WritePrefix P s (gateTicks c n) gateWrites := by
  obtain ⟨_, first, _, _, _, pre, _, last⟩ := h.stages
  exact writePrefix_append first.run (writePrefix_mono pre Finset.subset_union_left)
    (writePrefix_mono last.writes Finset.subset_union_right)

theorem post : Prepared c B t z.mem ∧ Branch.Result c n z.mem := by
  obtain ⟨_, _, _, _, _, _, ready, last⟩ := h.stages
  exact ⟨ready.keep last.frame, last.result⟩

theorem control : z.halted = false ∧
    z.pc = (if Regime.main c n then s.pc+81+(lowered no).size else s.pc+79) ∧
    At P z.pc (fragment ctl (lowered (if Regime.main c n then yes else no)) z.pc) := by
  obtain ⟨_, _, pc, _, _, _, _, last⟩ := h.stages
  refine ⟨last.live, ?_, last.here⟩
  rw [last.pc, pc]

theorem ticks : gateTicks c n ≤ 7*n.size+72 := by
  obtain ⟨_, _, _, _, _, _, _, last⟩ := h.stages
  have := last.cost
  rw [Branch.ticks_eq] at this
  unfold gateTicks
  omega

end GateRun
end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.gateTicks
#print axioms CVPRelease.SafeStart.test_exact
#print axioms CVPRelease.SafeStart.route_placed
#print axioms CVPRelease.SafeStart.gate_placed
#print axioms CVPRelease.SafeStart.GateRun.post
