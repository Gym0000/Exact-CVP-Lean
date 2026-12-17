import ExactCVP.ReleaseTapeRAMTape

/-! # Effective read addresses of the scalar cartridge -/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
  {m : LinftySVP.Algorithm.Memory} {w : Window} {p L i j : ℕ} {xs : List Bool}

private theorem reg_reads (p L : ℕ) : Draw.writes ⊆ packReads p L :=
  Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left

/-- In a positive iteration of the reader, the only indirect read is of
the next cell. Its pointer comes from the established loop invariant. -/
theorem readBit_reads (h : Draw.Ready m p xs i (j+1)) :
    readsIn (packReads p xs.length) Draw.readBit m := by
  have split := h.split
  have here : p+i ∈ packReads p xs.length :=
    Finset.mem_union_right _ (mem_rg.mpr ⟨by omega, by omega⟩)
  have src : (m 21).toNat = p+i := by rw [h.ptr, Int.toNat_natCast]
  have small (a : ℕ) (ha : a ∈ Draw.writes) := reg_reads p xs.length ha
  simp [Draw.readBit, readsIn, Reads, sources, Named.Op.lower, Op.instruction, src, here,
    small 20 (by decide), small 21 (by decide), small 22 (by decide),
    small 23 (by decide), small 24 (by decide)]

theorem scan_access (b : Draw.Bounds w p xs.length)
    (h : Draw.Ready s.mem p xs i j) (live : s.halted = false)
    (placed : At P s.pc (image Draw.scan s.pc)) :
    Accesses P s (9*j+3) (packReads p xs.length) Draw.writes := by
  have counter : 22 ∈ packReads p xs.length := reg_reads p xs.length (by decide)
  have control : ctl ∈ packReads p xs.length := reg_reads p xs.length Draw.ctrl_mem
  induction j generalizing s i with
  | zero =>
    have loop : At P s.pc
        (fragment ctl (.whilePos 22 (lowered (block Draw.readBit))) s.pc) := placed
    obtain ⟨jump, exitAt, _, _⟩ := loop.whileParts
    let x := testState 22 (s.pc+3) s
    have test : run P 1 s = PMF.pure x := test_run live jump
    have off : ¬0 < s.mem 22 := by rw [h.rem]; omega
    have pc : x.pc = s.pc+1 := by simp [x, testState_pc, off]
    exact Accesses.join (k := 1) (j := 2) test (Accesses.test jump counter)
      (Accesses.edge rfl (pc.symm ▸ exitAt) control Draw.ctrl_mem)
  | succ j ih =>
    have loop : At P s.pc
        (fragment ctl (.whilePos 22 (lowered (block Draw.readBit))) s.pc) := placed
    obtain ⟨jump, _, bodyAt, backAt⟩ := loop.whileParts
    let x := testState 22 (s.pc+3) s
    have test : run P 1 s = PMF.pure x := test_run live jump
    have on : 0 < s.mem 22 := by rw [h.rem]; omega
    have pc : x.pc = s.pc+3 := by simp [x, testState_pc, on]
    have atOps : At P x.pc (image (block Draw.readBit) x.pc) := pc.symm ▸ bodyAt
    have safe := Draw.readBit_safe b h
    have access := Accesses.block_access (s := x) safe (readBit_reads h)
      (Draw.readBit_writes _) rfl atOps
    obtain ⟨y, ym, ypc, yl, path⟩ := Steps.block Draw.readBit safe x rfl
    have span := path P rfl atOps P.length (Pilot.B.drawPlacement_end atOps (by decide))
    have edge : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
      rw [ypc, pc]
      exact backAt
    let z := transfer ctl s.pc y
    have edgeRun : run P 2 y = PMF.pure z := run_transfer _ _ _ _ (yl rfl) edge
    have again : At P z.pc (image Draw.scan z.pc) := by
      rw [show z.pc = s.pc from transfer_pc ..]
      exact placed
    have next : Draw.Ready z.mem p xs (i+1) j := by
      rw [show z.mem = y.mem.update ctl 1 from rfl, ym]
      exact (Draw.readBit_ready b h).transfer b
    rw [show 9*(j+1)+3 = 1+(6+(2+(9*j+3))) by omega]
    exact Accesses.join test (Accesses.test jump counter) (Accesses.join span.run access
      (Accesses.join edgeRun (Accesses.edge (yl rfl) edge control Draw.ctrl_mem)
        (ih next rfl again)))

theorem reader_access {t : Tape L} (b : Draw.Bounds w p L)
    (entry : Draw.Entry P p t s) :
    Accesses P s (Draw.ticks L) (packReads p L) Draw.writes := by
  have bound : Draw.Bounds w p (List.ofFn t).length := by rwa [List.length_ofFn]
  have atOps : At P s.pc (image (block Draw.setup) s.pc) := entry.placed.first
  have safe := Draw.setup_safe bound entry.input
  have reads : readsIn (packReads p L) Draw.setup s.mem := by
    simp [Draw.setup, readsIn, Reads, sources, Named.Op.lower, Op.instruction, packReads,
      Draw.writes, arguments]
  have init := Accesses.block_access safe reads (Draw.setup_writes _) entry.live atOps
  obtain ⟨y, ym, pc, yl, path⟩ := Steps.block Draw.setup safe s rfl
  have span := path P entry.live atOps P.length (Pilot.B.drawPlacement_end atOps (by decide))
  have atScan : At P y.pc (image Draw.scan y.pc) := by
    rw [pc]
    exact entry.placed.second
  have ready : Draw.Ready y.mem p (List.ofFn t) 0 (List.ofFn t).length := by
    rw [ym]
    exact Draw.setup_ready bound entry.input
  have tail := scan_access bound ready (yl entry.live) atScan
  rw [List.length_ofFn] at tail
  rw [show Draw.ticks L = 4 + (9*L+3) by unfold Draw.ticks; omega]
  exact Accesses.join span.run init tail

/-- The actual state produced by sampling is already the reader input.
There is no intermediate reload or implicit movement of data. -/
theorem handoff (h : TapeRun w P s p L) (placed : At P s.pc (image numberText s.pc))
    (t : Tape L) : Draw.Entry P p t (tapeOut s t) := by
  have a := h.args t
  refine ⟨Draw.InputAt.ofFn a.base a.len (h.tagged t), h.call.live t, ?_⟩
  rw [h.call.pc]
  exact placed.second

theorem reader_runs (h : TapeRun w P s p L) (b : Draw.Bounds w p L) (t : Tape L) :
    Runs w Draw.packText (tapeOut s t).mem (Draw.ticks L) Draw.writes (fun u =>
      Draw.OutputAt u p (List.ofFn t) ∧ (u 20).toNat = (Draw.ticket t).val ∧
      bits (u 20) ≤ L) :=
  Draw.draw_runs t b (h.args t).base (h.args t).len (h.tagged t)

end CVPRelease.TapeRAM
