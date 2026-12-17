import ExactCVP.Base
import ExactCVP.DrawCoin
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

/-- Any nonempty placed fragment ends within the caller. -/
theorem drawPlacement_end {P : Program} {pc : ℕ} {t : Stmt}
    (placed : At P pc (fragment ctl t pc)) (pos : 0 < t.size) :
    pc+t.size ≤ P.length := by
  by_contra! bad
  have idx : t.size-1 < (fragment ctl t pc).length := by rw [fragment_length]; omega
  have fetch := placed (t.size-1) idx
  rw [List.getElem?_eq_none (by omega : P.length ≤ pc+(t.size-1)),
    List.getElem?_eq_getElem idx] at fetch
  contradiction

noncomputable def drawTest (s : State) : State := testState 21 (s.pc+3) s

noncomputable def drawExit (s : State) : State :=
  transfer ctl (s.pc+(lowered drawBody).size+5) (drawTest s)

/-- Charged operations after the coin, including both instructions on the back edge. -/
noncomputable def drawNext (s : State) (b : Bool) : State :=
  transfer ctl s.pc (drawExec drawStoreOps (drawBit (drawTest s) b))

theorem drawTest_on {s : State} {ep L : ℕ} (h : DrawReady ep (L+1) s.mem) :
    (drawTest s).pc = s.pc+3 := by
  have on : 0 < s.mem 21 := by rw [h.left]; omega
  simp [drawTest, testState_pc, on]

theorem drawExit_ok {w : Window} {s : State} {P : Program} {ep : ℕ}
    (high : 257 < ep) (top : ep+0 ≤ w.hi) (h : DrawReady ep 0 s.mem)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawLoop) s.pc)) :
    DrawRun w P s (drawLoopTicks 0) (temps ∪ rg ep 0) (fun _ : Fin 0 → Bool => drawExit s) ∧
    (drawExit s).pc = s.pc+(lowered drawLoop).size ∧ (drawExit s).halted = false := by
  have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
  obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
  have room : s.pc+10 ≤ P.length := drawPlacement_end placed (by decide)
  have off : ¬0 < s.mem 21 := by rw [h.left]; omega
  have word : bits (s.mem 21) ≤ (w.env 0).width := by
    rw [h.left]
    exact address_word (Nat.zero_le _)
  have pc : (drawTest s).pc = s.pc+1 := by simp [drawTest, testState_pc, off]
  have first : Span w P.length P s (drawTest s) 1 :=
    Steps.testSpan live head (by omega) (by omega) word
  have reg : ctl < w.hi := by change 256 < w.hi; omega
  have edge : At P (drawTest s).pc [.const ctl 1,
      .jmpPos ctl (s.pc+(lowered drawBody).size+5)] := pc.symm ▸ exitAt
  have last : Span w P.length P (drawTest s) (drawExit s) 2 :=
    Steps.transferSpan rfl edge (by change s.pc+5+5 ≤ P.length; omega) reg
  have writes : WritePrefix P s 3 (temps ∪ rg ep 0) :=
    prefixIn_whileDone (r := r[21]) (body := drawBody) (m := s.mem) off
      (Finset.mem_union_left _ ctl_mem_temps) P s rfl live placed
  refine ⟨DrawRun.empty (first.join last) writes, ?_, rfl⟩
  rw [drawExit, transfer_pc]
  change s.pc+5+5 = s.pc+10
  omega

/-- For each value of the coin the same six instructions store the tag and
    return to the test. The next iteration only needs the updated registers. -/
theorem drawNext_ok {w : Window} {s : State} {P : Program} {ep L : ℕ}
    (high : 257 < ep) (top : ep+(L+1) ≤ w.hi) (h : DrawReady ep (L+1) s.mem)
    (placed : At P s.pc (fragment ctl (lowered drawLoop) s.pc)) (b : Bool) :
    Span w P.length P (drawBit (drawTest s) b) (drawNext s b) 6 ∧
    WritePrefix P (drawBit (drawTest s) b) 6 (temps ∪ rg ep 1) ∧
    (drawNext s b).pc = s.pc ∧ (drawNext s b).halted = false ∧
    (drawNext s b).mem ep = tag b ∧ DrawReady (ep+1) L (drawNext s b).mem := by
  have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
  obtain ⟨_, _, atBody, backAt⟩ := atLoop.whileParts
  have room : s.pc+10 ≤ P.length := drawPlacement_end placed (by decide)
  let x := drawBit (drawTest s) b
  have xpc : x.pc = s.pc+3+1 := congrArg (·+1) (drawTest_on h)
  have opsAt : At P x.pc (fragment ctl (lowered (block drawStoreOps)) x.pc) := by
    rw [xpc]
    exact atBody.second
  have blockEnd : x.pc+(lowered (block drawStoreOps)).size ≤ P.length := by
    change x.pc+4 ≤ P.length
    omega
  obtain ⟨span, writes, pc, live, head, ready⟩ :=
    DrawBlock.placed (s := x) (drawStore_ok high top h b) rfl opsAt blockEnd
  let y := drawExec drawStoreOps x
  have edge : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
    have pc' : y.pc = s.pc+3+(lowered drawBody).size := by
      change y.pc = x.pc+4 at pc
      change y.pc = s.pc+3+5
      omega
    rw [pc']
    exact backAt
  have reg : ctl < w.hi := by change 256 < w.hi; omega
  have last : Span w P.length P y (drawNext s b) 2 :=
    Steps.transferSpan live edge (by omega) reg
  refine ⟨span.join last, writePrefix_append span.run writes
    (drawTransfer_writes live edge (Finset.mem_union_left _ ctl_mem_temps)),
    transfer_pc .., rfl, ?_, ready.afterTransfer⟩
  have ne : ep ≠ ctl := by change ep ≠ 256; omega
  change (y.mem.update ctl 1) ep = tag b
  rw [Finsupp.update_apply, ite_eq_right ne]
  exact head

end Pilot.B
