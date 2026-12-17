import ExactCVP.ReleaseTapeRAMAccess

/-!
# Writer effects

The upstream writer's coarse scratch frame is refined here by following its
test, coin, store and transfer. Only the current tape cell can be the target
of the indirect store in one iteration.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives Pilot.B

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
  {w : Window} {p L : ℕ}

private theorem store_access (high : 257 < p) (top : p + (L+1) ≤ w.hi)
    (ready : DrawReady p (L+1) s.mem)
    (placed : At P s.pc (image drawLoop s.pc)) (b : Bool) :
    Accesses P (drawBit (drawTest s) b) 6 writerRegs (writerRegs ∪ {p}) := by
  have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
  obtain ⟨_, _, atBody, backAt⟩ := atLoop.whileParts
  let x := drawBit (drawTest s) b
  have xpc : x.pc = s.pc+3+1 := congrArg (·+1) (drawTest_on ready)
  have opsAt : At P x.pc (image (block drawStoreOps) x.pc) := by
    rw [xpc]
    exact atBody.second
  have path := drawStore_ok high top ready b
  obtain ⟨span, _, pc, live, _⟩ :=
    DrawBlock.placed (s := x) path rfl opsAt (drawPlacement_end opsAt (by decide))
  have edge : At P (drawExec drawStoreOps x).pc [.const ctl 1, .jmpPos ctl s.pc] := by
    rw [pc, xpc]
    exact backAt
  have rd : readsIn writerRegs drawStoreOps x.mem := by
    simp [drawStoreOps, readsIn, Reads, sources, Named.Op.lower, Op.instruction, writerRegs]
  have wr : writesIn (writerRegs ∪ {p}) drawStoreOps x.mem := by
    change writesIn _ _ (s.mem.update 23 (if b then 1 else 0))
    simp [drawStoreOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, ready.ptr, writerRegs]
  exact Accesses.join span.run (Accesses.block_access path.safe rd wr rfl opsAt)
    (Accesses.edge live edge (by decide) (Finset.mem_union_left _ (by decide)))

theorem loop_access (high : 257 < p) (top : p + L ≤ w.hi)
    (ready : DrawReady p L s.mem) (live : s.halted = false)
    (placed : At P s.pc (image drawLoop s.pc)) :
    Accesses P s (drawLoopTicks L) writerRegs (writerRegs ∪ rg p L) := by
  induction L generalizing p s with
  | zero =>
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
    obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
    have off : ¬0 < s.mem 21 := by rw [ready.left]; omega
    have pc : (drawTest s).pc = s.pc+1 := by simp [drawTest, testState_pc, off]
    have test : run P 1 s = PMF.pure (drawTest s) := test_run live head
    exact Accesses.join (k := 1) (j := 2) test (Accesses.test head (by decide))
      (Accesses.edge rfl (pc.symm ▸ exitAt) (by decide) (Finset.mem_union_left _ (by decide)))
  | succ L ih =>
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
    obtain ⟨head, _, bodyAt, _⟩ := atLoop.whileParts
    have test : run P 1 s = PMF.pure (drawTest s) := test_run live head
    have atCoin : At P (drawTest s).pc
        (fragment ctl (.atom (.fairBit 23)) (drawTest s).pc) := by
      rw [drawTest_on ready]
      exact bodyAt.first
    have flips : run P 1 (drawTest s) = coin.map (drawBit (drawTest s)) :=
      run_atom P ctl (.fairBit 23) _ rfl atCoin
    have fetch : P[(drawTest s).pc]? = some (.randBit 23) := by
      simpa [fragment, locations, Event.instruction, Op.instruction] using atCoin 0 (by simp [Stmt.size])
    have access : Accesses P (drawTest s) 1 writerRegs (writerRegs ∪ rg p (L+1)) :=
      ⟨atSteps_one fetch (by simp [Reads, sources]),
        prefixIn_atom (.fairBit r[23]) (m := (drawTest s).mem) (E := writerRegs ∪ rg p (L+1))
          (Finset.mem_union_left _ (by decide : 23 ∈ writerRegs)) P _ rfl rfl atCoin⟩
    rw [show drawLoopTicks (L+1) = 1+(1+(6+drawLoopTicks L)) by unfold drawLoopTicks; omega]
    refine Accesses.join test (Accesses.test head (by decide)) (Accesses.branch flips access ?_)
    intro b
    obtain ⟨span, _, pc, running, _, next⟩ := drawNext_ok high top ready placed b
    have again : At P (drawNext s b).pc (image drawLoop (drawNext s b).pc) := pc.symm ▸ placed
    have tail := ih (p := p+1) (by omega) (by omega) next running again
    have here : {p} ⊆ rg p (L+1) := Finset.singleton_subset_iff.mpr (mem_rg.mpr ⟨le_rfl, by omega⟩)
    exact Accesses.join span.run
      ((store_access high top ready placed b).mono (Finset.Subset.refl _)
        (Finset.union_subset_union (Finset.Subset.refl _) here))
      (tail.mono (Finset.Subset.refl _) (Finset.union_subset_union (Finset.Subset.refl _)
        (rg_subset (by omega) (by omega))))

theorem writer_access (high : 257 < p) (top : p + L ≤ w.hi)
    (args : Prepared s.mem p L) (live : s.halted = false)
    (placed : At P s.pc (image drawCode s.pc)) :
    Accesses P s (drawTicks L) (descriptors ∪ writerRegs) (writerRegs ∪ rg p L) := by
  have initAt : At P s.pc (image (block drawInitOps) s.pc) := placed.first
  have init := drawInit_ok high top args.start args.stop
  obtain ⟨span, _, pc, ok, ready⟩ :=
    DrawBlock.placed (s := s) init live initAt (drawPlacement_end initAt (by decide))
  let v := drawExec drawInitOps s
  have loopAt : At P v.pc (image drawLoop v.pc) := by
    rw [show v.pc = s.pc+(lowered (block drawInitOps)).size from pc]
    exact placed.second
  have rd : readsIn (descriptors ∪ writerRegs) drawInitOps s.mem := by
    simp [drawInitOps, readsIn, Reads, sources, Named.Op.lower, Op.instruction,
      descriptors, writerRegs]
  have wr : writesIn writerRegs drawInitOps s.mem := by
    simp [drawInitOps, writesIn, Named.Op.lower, Op.writeAddress, writerRegs]
  exact Accesses.join span.run
    ((Accesses.block_access init.safe rd wr live initAt).mono
      (Finset.Subset.refl _) Finset.subset_union_left)
    ((loop_access high top ready ok loopAt).mono Finset.subset_union_right (Finset.Subset.refl _))

end CVPRelease.TapeRAM
