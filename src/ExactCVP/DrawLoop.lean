import ExactCVP.Base
import ExactCVP.DrawRound
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

theorem drawTagged_cons {m : Memory} {ep : ℕ} {b : Bool} {xs : List Bool} :
    Tagged m ep (b :: xs) ↔ m ep = tag b ∧ Tagged m (ep+1) xs := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun i => ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using h i.succ
  · rintro ⟨head, tail⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using head
    · simpa [Nat.add_assoc, Nat.add_comm 1] using tail j

/-- Replay a tape through the charged test, tagged store, back edge and exit.
    This is a state observation. The machine code itself only uses fairBit. -/
noncomputable def drawLoopOut : (L : ℕ) → State → (Fin L → Bool) → State
  | 0, s, _ => drawExit s
  | L+1, s, t => drawLoopOut L (drawNext s (t 0)) (Fin.tail t)

theorem drawLoop_run {w : Window} {P : Program} {s : State} {ep L : ℕ}
    (high : 257 < ep) (top : ep+L ≤ w.hi) (h : DrawReady ep L s.mem)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered drawLoop) s.pc)) :
    DrawRun w P s (drawLoopTicks L) (temps ∪ rg ep L) (drawLoopOut L s) ∧
    ∀ t, (drawLoopOut L s t).pc = s.pc+(lowered drawLoop).size ∧
      (drawLoopOut L s t).halted = false ∧ Tagged (drawLoopOut L s t).mem ep (List.ofFn t) := by
  induction L generalizing s ep with
  | zero =>
    obtain ⟨path, pc, ok⟩ := drawExit_ok high top h live placed
    refine ⟨path, fun t => ⟨pc, ok, ?_⟩⟩
    rw [List.ofFn_zero]
    exact fun i => Fin.elim0 i
  | succ L ih =>
    have room : s.pc+10 ≤ P.length := drawPlacement_end placed (by decide)
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
    obtain ⟨jump, _, bodyAt, _⟩ := atLoop.whileParts
    have word : bits (s.mem 21) ≤ (w.env 0).width := by
      rw [h.left]
      exact address_word (by omega)
    have test : Span w P.length P s (drawTest s) 1 :=
      Steps.testSpan live jump (by omega) (by omega) word
    have atCoin : At P (drawTest s).pc
        (fragment ctl (.atom (.fairBit 23)) (drawTest s).pc) := by
      rw [drawTest_on h]
      exact bodyAt.first
    let g := fun b => drawLoopOut L (drawNext s b)
    have branches (b : Bool) :
        DrawRun w P (drawBit (drawTest s) b) (6+drawLoopTicks L)
          (temps ∪ rg ep (L+1)) (g b) ∧
        ∀ t, (g b t).pc = s.pc+(lowered drawLoop).size ∧ (g b t).halted = false ∧
          Tagged (g b t).mem ep (b :: List.ofFn t) := by
      obtain ⟨span, writes, pc, ok, head, ready⟩ := drawNext_ok high top h placed b
      have backAt : At P (drawNext s b).pc
          (fragment ctl (lowered drawLoop) (drawNext s b).pc) := pc.symm ▸ placed
      obtain ⟨tail, res⟩ := ih (s := drawNext s b) (ep := ep+1)
        (by omega) (by omega) ready ok backAt
      have tailSub : temps ∪ rg (ep+1) L ⊆ temps ∪ rg ep (L+1) :=
        Finset.union_subset_union (Finset.Subset.refl _) (rg_subset (by omega) (by omega))
      have headSub : temps ∪ rg ep 1 ⊆ temps ∪ rg ep (L+1) :=
        Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (by omega))
      refine ⟨(tail.mono tailSub).prepend span (writePrefix_mono writes headSub), fun t => ?_⟩
      obtain ⟨endPC, running, tags⟩ := res t
      rw [pc] at endPC
      have away : ep ∉ temps ∪ rg (ep+1) L := by
        simp only [Finset.mem_union, mem_temps, mem_rg]
        omega
      exact ⟨endPC, running, drawTagged_cons.mpr ⟨(tail.frame t ep away).trans head, tags⟩⟩
    have bit : 23 ∈ temps ∪ rg ep (L+1) := Finset.mem_union_left _ (by simp)
    have flips := DrawRun.fair (w := w) (g := g) rfl atCoin (by omega) bit
      (fun b => (branches b).1)
    refine ⟨?_, fun t => ?_⟩
    · rw [show drawLoopTicks (L+1) = 1+(1+(6+drawLoopTicks L)) by unfold drawLoopTicks; omega]
      exact flips.prepend test (drawJump_writes jump)
    · rw [List.ofFn_succ]
      exact (branches (t 0)).2 (Fin.tail t)

end Pilot.B
