import ExactCVP.ReleaseBucketDrawSchedule

/-! # The exact schedule of fair-bit fetches in the placed program -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

open Pilot.B

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State} {w : Window} {u n Q b p L : ℕ}

private theorem store_silent (high : 257 < p) (top : p + (L+1) ≤ w.hi)
    (ready : DrawReady p (L+1) s.mem) (placed : At P s.pc (image drawLoop s.pc))
    (bit : Bool) : Silent P (drawBit (drawTest s) bit) 6 := by
  have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
  obtain ⟨_, _, atBody, backAt⟩ := atLoop.whileParts
  let x := drawBit (drawTest s) bit
  have xpc : x.pc = s.pc+3+1 := congrArg (·+1) (drawTest_on ready)
  have opsAt : At P x.pc (image (block drawStoreOps) x.pc) := by
    rw [xpc]
    exact atBody.second
  have cert := drawStore_ok high top ready bit
  obtain ⟨span, _, pc, live, _⟩ :=
    DrawBlock.placed (s := x) cert rfl opsAt (drawPlacement_end opsAt (by decide))
  have edge : At P (drawExec drawStoreOps x).pc [.const ctl 1, .jmpPos ctl s.pc] := by
    rw [pc, xpc]
    exact backAt
  exact Silent.join span.run
    ((Exact.block cert).silent (s := x) (by decide) rfl rfl opsAt) (Silent.edge live edge)

theorem loop_schedule (high : 257 < p) (top : p + L ≤ w.hi)
    (ready : DrawReady p L s.mem) (live : s.halted = false)
    (placed : At P s.pc (image drawLoop s.pc)) :
    CoinSchedule P s (drawLoopTicks L) 1 L := by
  induction L generalizing p s with
  | zero =>
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
    obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
    have off : ¬0 < s.mem 21 := by rw [ready.left]; omega
    have pc : (drawTest s).pc = s.pc+1 := by simp [drawTest, LinftySVP.Algorithm.Structured.testState_pc, off]
    have test : run P 1 s = PMF.pure (drawTest s) := test_run live head
    have edge : At P (drawTest s).pc [.const ctl 1,
        .jmpPos ctl (s.pc+(lowered drawBody).size+5)] := pc.symm ▸ exitAt
    exact (Silent.join test (Silent.test head) (Silent.edge rfl edge)).empty
  | succ L ih =>
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
    obtain ⟨head, _, bodyAt, _⟩ := atLoop.whileParts
    have test : run P 1 s = PMF.pure (drawTest s) := test_run live head
    have atCoin : At P (drawTest s).pc
        (fragment ctl (.atom (.fairBit 23)) (drawTest s).pc) := by
      rw [drawTest_on ready]
      exact bodyAt.first
    have flips : run P 1 (drawTest s) = LinftySVP.Algorithm.coin.map (drawBit (drawTest s)) :=
      run_atom P ctl (.fairBit 23) _ rfl atCoin
    have fetch : P[(drawTest s).pc]? = some (.randBit 23) := by
      exact atCoin 0 (by simp [LinftySVP.Algorithm.Structured.Stmt.size])
    rw [show drawLoopTicks (L+1) = 1+(1+(6+drawLoopTicks L)) by unfold drawLoopTicks; omega]
    refine CoinSchedule.prepend (f := 0) test (Silent.test head)
      (CoinSchedule.flip fetch flips (fun bit => ?_))
    obtain ⟨span, _, pc, ok, _, next⟩ := drawNext_ok high top ready placed bit
    have again : At P (drawNext s bit).pc (image drawLoop (drawNext s bit).pc) :=
      pc.symm ▸ placed
    exact CoinSchedule.prepend span.run (store_silent high top ready placed bit)
      (ih (p := p+1) (by omega) (by omega) next ok again)

theorem tape_schedule (high : 257 < p) (top : p + L ≤ w.hi)
    (args : Args s.mem p L) (live : s.halted = false)
    (placed : At P s.pc (image tapeText s.pc)) :
    CoinSchedule P s (tapeTicks L) 6 L := by
  obtain ⟨span, _, ok, ready, _, atDraw⟩ := tape_transition high top args live placed
  have setupQuiet : Silent P s 2 :=
    (Exact.block (descriptor_ok high top args)).silent (by decide) rfl live placed.first
  have atInit : At P (writerEntry s).pc (image (block drawInitOps) (writerEntry s).pc) :=
    atDraw.first
  have init := drawInit_ok high top ready.start ready.stop
  obtain ⟨steps, _, pc, running, inv⟩ :=
    DrawBlock.placed (s := writerEntry s) init ok atInit (drawPlacement_end atInit (by decide))
  let z := drawExec drawInitOps (writerEntry s)
  have loopAt : At P z.pc (image drawLoop z.pc) := by
    rw [show z.pc = (writerEntry s).pc+(lowered (block drawInitOps)).size from pc]
    exact atDraw.second
  exact CoinSchedule.prepend span.run setupQuiet (CoinSchedule.prepend steps.run
    ((Exact.block init).silent (s := writerEntry s) (by decide) rfl ok atInit)
    (loop_schedule high top inv running loopAt))

/-- The only random operations are the L fetches at times setupTicks + 6 + 8i.
This counts instructions on every path, including the failed final loop test. -/
theorem coin_schedule (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    CoinSchedule P s (ticks u n) (setupTicks u + 6) (len u n) := by
  have room : Room (win u n Q p high) u n Q p := ⟨high, le_rfl, le_rfl⟩
  obtain ⟨z, ret, path⟩ := physical_run room pos e live placed
  have atTail : At P z.pc (image (.seq tapeText finish) z.pc) := by
    rw [path.before.pc]
    exact placed.second
  have quiet : Silent P s (setupTicks u) :=
    (setup_exact room pos e).silent (by decide) rfl live placed.first
  have core := tape_schedule high room.top path.args path.before.live atTail.first
  refine CoinSchedule.prepend path.before.span.run quiet
    (core.append path.writer.call.law ?_ ?_)
  · intro t ht
    rw [tape_ticks]
    omega
  · intro t
    have fr := path.writer.call.frame (tapeLaw_mem t)
    have sub : setupWrites ∪ tapeWrites p (len u n) ⊆ writes u n p :=
      Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left
    have entry := entry_frame high ((path.before.frame.union_trans fr).mono sub) e
    have cert := finish_exact room entry (path.log.writer high fr) (path.writer.args t)
    refine cert.silent (by decide) rfl (path.writer.call.live t) ?_
    rw [path.writer.call.pc]
    exact atTail.second

#print axioms loop_schedule
#print axioms tape_schedule
#print axioms coin_schedule

end CVPRelease.BucketDraw

