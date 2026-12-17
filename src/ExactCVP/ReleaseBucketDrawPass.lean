import ExactCVP.ReleaseBucketDrawStores

/-! # One tagged write per draw address, with no clearing pass -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

open Pilot.B RSA.Machine.Primitives

variable {P : LinftySVP.Algorithm.Program} {s y : LinftySVP.Algorithm.State}
  {w : Window} {u n Q b p L i : ℕ}

private theorem writer_low : ∀ a ∈ writerRegs, a ≤ 256 := by
  intro a ha
  simp [writerRegs] at ha
  omega

theorem loop_stores (high : 257 < p) (top : p + L ≤ w.hi)
    (ready : DrawReady p L s.mem) (live : s.halted = false)
    (placed : At P s.pc (image drawLoop s.pc)) :
    StorePlan P s (drawLoopTicks L) 3 p L := by
  induction L generalizing p s with
  | zero =>
    have wr := (loop_access high top ready live placed).2
    rw [rg_zero, Finset.union_empty] at wr
    exact StorePlan.empty wr writer_low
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
    have flipWrite : WritePrefix P (drawTest s) 1 writerRegs :=
      prefixIn_atom (.fairBit r[23]) (m := (drawTest s).mem) (E := writerRegs)
        (by decide : 23 ∈ writerRegs) P _ rfl rfl atCoin
    rw [show drawLoopTicks (L+1) = 1+(1+(6+drawLoopTicks L)) by unfold drawLoopTicks; omega]
    refine StorePlan.prepend (f := 2) test (drawJump_writes head) writer_low
      (StorePlan.pre (f := 1) flipWrite writer_low ?_)
    rw [flips]
    intro x hx
    obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    obtain ⟨span, _, pc, ok, _, next⟩ := drawNext_ok high top ready placed bit
    have again : At P (drawNext s bit).pc (image drawLoop (drawNext s bit).pc) :=
      pc.symm ▸ placed
    exact StorePlan.cons (store_round high top ready placed bit) span.run
      (ih (p := p+1) (by omega) (by omega) next ok again)

theorem tape_stores (high : 257 < p) (top : p + L ≤ w.hi)
    (args : Args s.mem p L) (live : s.halted = false)
    (placed : At P s.pc (image tapeText s.pc)) :
    StorePlan P s (tapeTicks L) 8 p L := by
  obtain ⟨span, _, ok, ready, access, atDraw⟩ := tape_transition high top args live placed
  have atInit : At P (writerEntry s).pc (image (block drawInitOps) (writerEntry s).pc) :=
    atDraw.first
  have init := drawInit_ok high top ready.start ready.stop
  obtain ⟨steps, wr, pc, running, inv⟩ :=
    DrawBlock.placed (s := writerEntry s) init ok atInit (drawPlacement_end atInit (by decide))
  let z := drawExec drawInitOps (writerEntry s)
  have loopAt : At P z.pc (image drawLoop z.pc) := by
    rw [show z.pc = (writerEntry s).pc+(lowered (block drawInitOps)).size from pc]
    exact atDraw.second
  exact StorePlan.prepend span.run access.2 (by intro a ha; simp [descriptors] at ha; omega)
    (StorePlan.prepend steps.run wr (by intro a ha; rw [mem_temps] at ha; omega)
      (loop_stores high top inv running loopAt))

/-- Every address at or above 257 is untouched except for the single
store to p + t two transitions after the corresponding fair fetch. -/
theorem single_pass (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    StorePlan P s (ticks u n) (setupTicks u + 8) p (len u n) := by
  have room : Room (win u n Q p high) u n Q p := ⟨high, le_rfl, le_rfl⟩
  obtain ⟨z, ret, path⟩ := physical_run room pos e live placed
  have atTail : At P z.pc (image (.seq tapeText finish) z.pc) := by
    rw [path.before.pc]
    exact placed.second
  have core := tape_stores high room.top path.args path.before.live atTail.first
  refine StorePlan.prepend path.before.span.run path.before.writes ?_
    (core.append (E := finishWrites) ?_ ?_ ?_)
  · intro a ha
    simp [setupWrites, logWrites, arguments] at ha
    omega
  · intro t ht
    rw [tape_ticks]
    omega
  · rw [path.writer.call.law]
    intro y hy
    obtain ⟨t, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (path.after t).writes
  · intro a ha
    simp [finishWrites, fieldWrites, tableWrites, endWrites] at ha
    omega

/-- An exact frame for the partially written tape. At the store itself,
the target still contains its arbitrary old value. -/
theorem before_store (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc))
    (t : Fin (len u n)) (hi : i ≤ setupTicks u + 8 + 8*t.val)
    (hy : y ∈ (run P i s).support) : y.mem (p+t.val) = s.mem (p+t.val) := by
  have inTime : i ≤ ticks u n := by rw [ticks, tape_ticks]; omega
  let E := (writes u n p).erase (p+t.val)
  have wr : WritePrefix P s i E := by
    intro j hj x hx ok op fetch a hit
    refine Finset.mem_erase.mpr ⟨?_, prefixIn high pos e P s rfl live placed j
      (hj.trans_le inTime) x hx ok op fetch a hit⟩
    intro eq
    have highAddr : 256 < a := by omega
    have cell : WritesCell P x a := ⟨op, fetch, hit⟩
    obtain ⟨v, _, step, addr⟩ :=
      (single_pass high pos e live placed j (hj.trans_le inTime) x hx ok a highAddr).mp cell
    omega
  exact wr.frame i le_rfl y hy _ (by simp [E])

#print axioms single_pass
#print axioms before_store

end CVPRelease.BucketDraw

