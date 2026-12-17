import ExactCVP.ReleaseTapeRAMResources

/-! # Empty calls and their smaller physical write footprints -/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

def emptyTape : Tape 0 := Fin.elim0
def emptyTicket : Ticket 0 := ⟨0, by decide⟩
def emptyWriterRegs : Finset ℕ := {20, 21, 22, 256}
def emptyWrites := descriptors ∪ emptyWriterRegs
def emptyNumberWrites := descriptors ∪ writerRegs

variable {w : Window} {p : ℕ} {m : LinftySVP.Algorithm.Memory}
  {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}

private theorem empty_core (high : 257 < p) (top : p ≤ w.hi) (args : Prepared m p 0) :
    PrefixIn Pilot.B.drawCode m 6 emptyWriterRegs := by
  have init := Pilot.B.drawInit_ok (w := w) (L := 0) high top args.start args.stop
  have wr : writesIn emptyWriterRegs Pilot.B.drawInitOps m := by
    simp [writesIn, Pilot.B.drawInitOps, Named.Op.lower, Op.writeAddress, emptyWriterRegs]
  have off : ¬0 < evalBlock Pilot.B.drawInitOps m 21 := by rw [init.result.left]; simp
  have tail : PrefixIn Pilot.B.drawLoop (evalBlock Pilot.B.drawInitOps m) 3 emptyWriterRegs :=
    prefixIn_whileDone (r := r[21]) (body := Pilot.B.drawBody) off (by decide)
  have path := prefixIn_seq (Steps.block _ init.safe)
    (prefixIn_block _ init.safe wr) tail
  rw [Finset.union_self] at path
  exact path

/-- No coin scratch, reader scratch, or output cell is ever written. -/
theorem empty_prefixIn (high : 257 < p) (args : Args m p 0) :
    PrefixIn tapeText m 8 emptyWrites := by
  let w := Draw.tightWindow p 0 high
  have prep := descriptor_ok (w := w) high le_rfl args
  exact prefixIn_seq (Steps.block _ prep.safe) (prefixIn_block _ prep.safe prep.writes)
    (empty_core (w := w) high le_rfl prep.result)

private theorem empty_reader (b : Draw.Bounds w p 0) (h : Draw.InputAt m p []) :
    PrefixIn Draw.packText m 7 writerRegs := by
  have init := Draw.setup_ready b h
  have safe := Draw.setup_safe b h
  have wr : writesIn writerRegs Draw.setup m := by
    simp [writesIn, Draw.setup, Named.Op.lower, Op.writeAddress, writerRegs]
  have off : ¬0 < evalBlock Draw.setup m 22 := by rw [init.rem]; simp
  have tail : PrefixIn Draw.scan (evalBlock Draw.setup m) 3 writerRegs :=
    prefixIn_whileDone (r := r[22]) (body := block Draw.readBit) off (by decide)
  have path := prefixIn_seq (Steps.block _ safe)
    (prefixIn_block _ safe wr) tail
  rw [Finset.union_self] at path
  exact path

theorem empty_number_prefixIn (high : 257 < p) (args : Args m p 0) :
    PrefixIn numberText m 15 emptyNumberWrites := by
  rintro P s rfl live placed
  have h := tape_run (w := Draw.tightWindow p 0 high) high le_rfl args live placed.first
  have pre := empty_prefixIn high args P s rfl live placed.first
  have sub : emptyWrites ⊆ emptyNumberWrites := by decide
  refine Pilot.B.drawWritePrefix_map (i := 8) (k := 7) h.call.law (writePrefix_mono pre sub) ?_
  intro t
  have entry := handoff h placed t
  have input := entry.input
  rw [List.ofFn_zero] at input
  exact writePrefix_mono (empty_reader (Draw.tight_bounds p 0 high) input P _ rfl
    entry.live entry.placed) Finset.subset_union_right

theorem tape_zero (high : 257 < p) (args : Args s.mem p 0) (live : s.halted = false)
    (placed : At P s.pc (image tapeText s.pc)) :
    let z := tapeOut s emptyTape
    run P 8 s = PMF.pure z ∧ z.pc = s.pc + 15 ∧ z.halted = false ∧
      Prepared z.mem p 0 ∧ WritePrefix P s 8 emptyWrites ∧ SameOutside emptyWrites s.mem z.mem := by
  have h := tape_run (w := Draw.tightWindow p 0 high) high le_rfl args live placed
  have pre := empty_prefixIn high args P s rfl live placed
  refine ⟨?_, h.call.pc _, h.call.live _, h.args _, pre,
    pre.frame _ le_rfl _ (h.call.physical (tapeLaw_mem emptyTape))⟩
  have unique : tapeOut (L := 0) s = Function.const (Tape 0) (tapeOut s emptyTape) :=
    funext fun t => congrArg (tapeOut s) (Subsingleton.elim t emptyTape)
  exact h.call.law.trans (by rw [unique, PMF.map_const]; rfl)

theorem number_zero (high : 257 < p) (args : Args s.mem p 0) (live : s.halted = false)
    (placed : At P s.pc (image numberText s.pc)) :
    ∃ z, run P 15 s = PMF.pure z ∧ z.pc = s.pc + 30 ∧ z.halted = false ∧
      z.mem 20 = 0 ∧ bits (z.mem 20) = 0 ∧ WritePrefix P s 15 emptyNumberWrites ∧
      SameOutside emptyNumberWrites s.mem z.mem := by
  obtain ⟨ret, h⟩ := number_run (w := Draw.tightWindow p 0 high) high le_rfl le_rfl args live placed
  have pre := empty_number_prefixIn high args P s rfl live placed
  have result := h.result emptyTicket
  refine ⟨ret emptyTicket, ?_, h.call.pc _, h.call.live _, result.1, Nat.eq_zero_of_le_zero result.2,
    pre, pre.frame _ le_rfl _ (h.call.physical (numberLaw_mem emptyTicket))⟩
  have unique : ret = Function.const (Ticket 0) (ret emptyTicket) := by
    funext a
    exact congrArg ret (Fin.ext (show a.val = emptyTicket.val by
      have ht : a.val < 1 := a.isLt
      change a.val = 0
      omega))
  exact h.call.law.trans (by rw [unique, PMF.map_const]; rfl)

end CVPRelease.TapeRAM
