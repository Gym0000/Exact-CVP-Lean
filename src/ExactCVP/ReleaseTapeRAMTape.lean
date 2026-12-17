import ExactCVP.ReleaseTapeRAMWriter

/-! # The complete tape at an arbitrary physical placement -/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

abbrev Tape (L : ℕ) := Fin L → Bool

/-- A postcondition on all L resident cells, in address order. -/
def Resident {L : ℕ} (m : LinftySVP.Algorithm.Memory) (p : ℕ) (t : Tape L) : Prop :=
  ∀ i, m (p + i.val) = Pilot.B.tag (t i)

noncomputable def tapeLaw (L : ℕ) : PMF (Tape L) := Pilot.B.drawUniform (Tape L)

theorem tapeLaw_mem {L : ℕ} (t : Tape L) : t ∈ (tapeLaw L).support := Pilot.B.drawUniform_mem t

theorem tapeLaw_fair (L : ℕ) : tapeLaw L = Draw.fairBits L := by
  rw [Draw.fairBits_uniform]
  rfl

/-- These state functions are for specifying observations of the physical run. -/
noncomputable def writerEntry (s : LinftySVP.Algorithm.State) :=
  Pilot.B.drawExec descriptorOps s

noncomputable def tapeOut {L : ℕ} (s : LinftySVP.Algorithm.State) (t : Tape L) :=
  Pilot.B.drawOut (writerEntry s) t

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
  {m u : LinftySVP.Algorithm.Memory} {w : Window} {p q L j : ℕ}

/-- The first two instructions synthesize both descriptors from the arguments.
In particular this is the writer's actual PC and charged starting state. -/
theorem tape_transition (high : 257 < p) (top : p + L ≤ w.hi) (args : Args s.mem p L)
    (live : s.halted = false) (placed : At P s.pc (image tapeText s.pc)) :
    Span w P.length P s (writerEntry s) 2 ∧
    (writerEntry s).pc = s.pc + 2 ∧ (writerEntry s).halted = false ∧
    Prepared (writerEntry s).mem p L ∧
    Accesses P s 2 {200, 201, 208} descriptors ∧
    At P (writerEntry s).pc (image Pilot.B.drawCode (writerEntry s).pc) := by
  have atOps : At P s.pc (image (block descriptorOps) s.pc) := placed.first
  obtain ⟨span, _, pc, ok, ready⟩ := Pilot.B.DrawBlock.placed (s := s)
    (descriptor_ok high top args) live atOps (Pilot.B.drawPlacement_end atOps (by decide))
  refine ⟨span, pc, ok, ready, descriptor_access high top args live atOps, ?_⟩
  rw [show (writerEntry s).pc = s.pc + 2 from pc]
  exact placed.second

structure TapeRun (w : Window) (P : LinftySVP.Algorithm.Program)
    (s : LinftySVP.Algorithm.State) (p L : ℕ) : Prop where
  call : Call w P s (tapeTicks L) 15 (tapeWrites p L) (tapeLaw L) (tapeOut s)
  reads : AtSteps P (tapeTicks L) s (Reads tapeReads)
  args : ∀ t : Tape L, Prepared (tapeOut s t).mem p L
  resident : ∀ t : Tape L, Resident (tapeOut s t).mem p t

/-- No initial values are required at 206, 208, in the working registers, or
in the output interval. Nothing in the caller beyond the placement is fixed. -/
theorem tape_run (high : 257 < p) (top : p + L ≤ w.hi) (args : Args s.mem p L)
    (live : s.halted = false) (placed : At P s.pc (image tapeText s.pc)) :
    TapeRun w P s p L := by
  obtain ⟨span, pc, ok, ready, init, atDraw⟩ := tape_transition high top args live placed
  obtain ⟨law, res⟩ := Pilot.B.draw_run high top rfl ready.start ready.stop ok atDraw
  have access := writer_access high top ready ok atDraw
  have core : Call w P (writerEntry s) (Pilot.B.drawTicks L) 13 (writerRegs ∪ rg p L)
      (tapeLaw L) (tapeOut s) :=
    ⟨law, fun t => (res t).1, fun t => (res t).2.1, fun t => (res t).2.2.2.2,
      Pilot.B.draw_prefixBounds high top rfl ready.start ready.stop ok atDraw, access.2⟩
  refine ⟨?_, ?_, ?_, fun t => Draw.tagged_ofFn_iff.mp (res t).2.2.2.1⟩
  · rw [tapeWrites, Finset.union_assoc]
    exact core.prepend span pc init.2
  · exact atSteps_join span.run
      (init.mono (by decide : {200,201,208} ⊆ tapeReads) (Finset.Subset.refl _)).1
      (access.mono (by decide : descriptors ∪ writerRegs ⊆ tapeReads) (Finset.Subset.refl _)).1
  · intro t
    apply ready.frame (core.frame (tapeLaw_mem t))
    all_goals simp only [Finset.mem_union, mem_rg, writerRegs, Finset.mem_insert,
      Finset.mem_singleton]; omega

theorem tape_prefixIn (high : 257 < p) (top : p + L ≤ w.hi) (args : Args m p L) :
    PrefixIn tapeText m (tapeTicks L) (tapeWrites p L) := by
  rintro P s rfl live placed
  exact (tape_run high top args live placed).call.writes

theorem tape_segment (high : 257 < p) (top : p + L ≤ w.hi) (args : Args s.mem p L)
    (live : s.halted = false) (placed : At P s.pc (image tapeText s.pc)) :
    Flow.Segment P s (tapeTicks L) (exits (tapeLaw L) (tapeOut s) (tapeTicks L)) :=
  (tape_run high top args live placed).call.segment

theorem TapeRun.tagged (h : TapeRun w P s p L) (t : Tape L) :
    Pilot.B.Tagged (tapeOut s t).mem p (List.ofFn t) :=
  Draw.tagged_ofFn_iff.mpr (h.resident t)

theorem TapeRun.marginal (h : TapeRun w P s p L) :
    (run P (tapeTicks L) s).map (Draw.observe p L) = tapeLaw L := by
  apply h.call.observe
  intro t
  funext i
  rw [Draw.observe, h.resident t i]
  cases t i <;> decide

/-- Old values at any subset of output addresses can never contribute to a
writer operand, a store target, or an instruction price. -/
theorem TapeRun.blind (h : TapeRun w P s p L) (high : 257 < p) :
    AtSteps P (tapeTicks L) s (fun m i => ∀ v, SameOutside (rg p L) m v →
      operands v i = operands m i ∧ memoryAddresses v i = memoryAddresses m i ∧
      writeTarget v i = writeTarget m i ∧ instructionCost v i = instructionCost m i) := by
  intro n hn z hz live i fetch v eq
  apply sources_sound
  intro a ha
  have small := h.reads n hn z hz live i fetch a ha
  apply eq
  simp only [tapeReads, descriptors, writerRegs, arguments, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, mem_rg] at small ⊢
  omega

theorem high_frame (fr : SameOutside (numberWrites p L) m u) (a : ℕ)
    (hi : 256 < a) (away : a < p ∨ p + L ≤ a) : u a = m a := by
  apply fr
  simp only [numberWrites, descriptors, Draw.writes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_rg]
  omega

theorem resident_frame {n : ℕ} {t : Tape n} (high : 256 < q) (sep : apart q n p L)
    (fr : SameOutside (numberWrites p L) m u) (old : Resident m q t) : Resident u q t := by
  intro i
  apply Eq.trans _ (old i)
  exact high_frame fr _ (by omega) (by rcases sep with h | h <;> omega)

/-- The previous bank remains readable even in the middle of the next draw. -/
theorem TapeRun.earlier (h : TapeRun w P s p L) {n : ℕ} {t : Tape n}
    (high : 256 < q) (earlier : q + n ≤ p) (old : Resident s.mem q t)
    (hj : j ≤ tapeTicks L) {v : LinftySVP.Algorithm.State} (hv : v ∈ (run P j s).support) :
    Resident v.mem q t :=
  resident_frame high (Or.inl earlier)
    ((h.call.writes.frame j hj v hv).mono (tape_subset_number p L)) old

/-- Each realized caller exit chooses its own physical placement and base.
The new tape is independent of that exit, including all counter metadata. -/
theorem tape_after {α : Type} {prior : PMF (Flow.Exit α)} (first : Flow.Segment P s j prior)
    (p : Flow.Exit α → ℕ) (L : ℕ)
    (ready : ∀ x ∈ prior.support, 257 < p x ∧ Args x.state.mem (p x) L ∧
      x.state.halted = false ∧ At P x.state.pc (image tapeText x.state.pc)) :
    Flow.Segment P s (j + tapeTicks L)
      (fresh prior (tapeLaw L) (fun x => tapeOut x.state) (tapeTicks L)) ∧
    ∀ x, ∀ hx : x ∈ prior.support,
      TapeRun (Draw.tightWindow (p x) L (ready x hx).1) P x.state (p x) L := by
  have runAt (x) (hx : x ∈ prior.support) := tape_run (ready x hx).1
    (w := Draw.tightWindow (p x) L (ready x hx).1) le_rfl
    (ready x hx).2.1 (ready x hx).2.2.1 (ready x hx).2.2.2
  exact ⟨fresh_segment first (fun x hx => (runAt x hx).call.law), runAt⟩

end CVPRelease.TapeRAM
