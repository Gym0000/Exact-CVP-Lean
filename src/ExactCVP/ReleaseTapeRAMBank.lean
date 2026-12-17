import ExactCVP.ReleaseTapeRAMMultiplier

/-!
# Two consecutive draws in one bank

The first segment leaves K resident bits. A short block uses the actual
exclusive limit in 208 as the next base and takes the next width from 202.
The second segment leaves L more bits and the corresponding integer.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- The second call in the same program starts at each realized
state. No state or counter is replaced while multiplying the two laws. -/
noncomputable def independent {α β : Type} (μ : PMF α) (ν : PMF β) : PMF (α × β) :=
  μ.bind fun x => ν.map (Prod.mk x)

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
  {w : Window} {p K L : ℕ} {m : LinftySVP.Algorithm.Memory}

theorem Call.pair {α β : Type} {μ : PMF α} {ν : PMF β}
    {f : α → LinftySVP.Algorithm.State} {g : α → β → LinftySVP.Algorithm.State}
    {j k b d : ℕ} {E F : Finset ℕ} (first : Call w P s j b E μ f)
    (next : ∀ x, Call w P (f x) k d F ν (g x)) :
    Call w P s (j+k) (b+d) (E ∪ F) (independent μ ν) (Function.uncurry g) := by
  refine ⟨?_, ?_, ?_, ?_, first.bounds.append first.law ?_,
    Pilot.B.drawWritePrefix_map first.law
      (writePrefix_mono first.writes Finset.subset_union_left)
      (fun x => writePrefix_mono (next x).writes Finset.subset_union_right)⟩
  · rw [first.resume, independent, PMF.map_bind]
    apply congrArg (PMF.bind μ)
    funext x
    rw [(next x).law, PMF.map_comp]
    rfl
  · rintro ⟨x, y⟩
    rw [Function.uncurry_apply_pair, (next x).pc, first.pc, Nat.add_assoc]
  · rintro ⟨x, y⟩
    exact (next x).live y
  · rintro ⟨x, y⟩
    rw [Function.uncurry_apply_pair, Nat.mul_add]
    have := first.time x
    have := (next x).time y
    omega
  · intro u hu
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    exact (next x).bounds

def advanceOps : Ops :=
  [.const r[201] 0, .add r[200] r[208] r[201], .add r[201] r[202] r[201]]

def nextText : Text := .seq (block advanceOps) numberText
def bankText : Text := .seq tapeText nextText

def bankTicks (K L : ℕ) := tapeTicks K + (3 + numberTicks L)
def bankWrites (p K L : ℕ) := tapeWrites p K ∪ (arguments ∪ numberWrites (p+K) L)
def bankReads (p K L : ℕ) := insert 202 (numberReads (p+K) L)

theorem bank_size : (lowered bankText).size = 48 := rfl
theorem bank_ticks (K L : ℕ) : bankTicks K L = 8*K + 17*L + 26 := by
  rw [bankTicks, tape_ticks, number_ticks]
  omega

theorem bank_writes (p K L : ℕ) :
    bankWrites p K L = arguments ∪ numberWrites p (K+L) := by
  ext a
  simp only [bankWrites, tapeWrites, numberWrites, rg_split p K L,
    Finset.mem_union, writerRegs, Draw.writes, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem advance_ok (high : 257 < p) (top : p+L ≤ w.hi)
    (endPt : m 208 = (p : ℤ)) (len : m 202 = (L : ℤ)) :
    Pilot.B.DrawBlock w advanceOps m arguments (fun u => Args u p L) := by
  have hp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have hl : addressBits L ≤ (w.env 0).width := address_word (by omega)
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  constructor
  · simp [advanceOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, endPt, len, hp, hl, zero]
    omega
  · simp [advanceOps, writesIn, Named.Op.lower, Op.writeAddress, arguments]
  · constructor <;> simp [advanceOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, endPt, len]

theorem advance_runs (high : 257 < p) (top : p+L ≤ w.hi)
    (endPt : m 208 = (p : ℤ)) (len : m 202 = (L : ℤ)) :
    Runs w (block advanceOps) m 3 arguments (fun u => Args u p L) :=
  (advance_ok high top endPt len).runs

noncomputable def nextEntry (s : LinftySVP.Algorithm.State) := Pilot.B.drawExec advanceOps s

structure NextRun (w : Window) (P : LinftySVP.Algorithm.Program)
    (s : LinftySVP.Algorithm.State) (p L : ℕ) (ret : Ticket L → LinftySVP.Algorithm.State) : Prop where
  span : Span w P.length P s (nextEntry s) 3
  access : Accesses P s 3 {201, 202, 208} arguments
  next : NumberRun w P (nextEntry s) p L ret
  call : Call w P s (3+numberTicks L) 33 (arguments ∪ numberWrites p L) (numberLaw L) ret

theorem next_run (high : 257 < p) (top : p+L ≤ w.hi) (wide : L ≤ w.width)
    (endPt : s.mem 208 = (p : ℤ)) (len : s.mem 202 = (L : ℤ))
    (live : s.halted = false) (placed : At P s.pc (image nextText s.pc)) :
    ∃ ret, NextRun w P s p L ret := by
  have atOps : At P s.pc (image (block advanceOps) s.pc) := placed.first
  have init := advance_ok high top endPt len
  obtain ⟨span, _, pc, ok, args⟩ := Pilot.B.DrawBlock.placed (s := s)
    init live atOps (Pilot.B.drawPlacement_end atOps (by decide))
  have rd : readsIn {201, 202, 208} advanceOps s.mem := by
    simp [advanceOps, readsIn, Reads, sources, Named.Op.lower, Op.instruction]
  have access := Accesses.block_access init.safe rd init.writes live atOps
  have part : At P (nextEntry s).pc (image numberText (nextEntry s).pc) := by
    rw [show (nextEntry s).pc = s.pc + 3 from pc]
    exact placed.second
  obtain ⟨ret, next⟩ := number_run high top wide args ok part
  exact ⟨ret, span, access, next, next.call.prepend span pc access.2⟩

/-- All later prefixes keep the first sample intact. This includes the
register changes, every coin, all stores, and the complete reader scan. -/
theorem NextRun.earlier {q : ℕ} {t : Tape K} {ret : Ticket L → LinftySVP.Algorithm.State}
    (h : NextRun w P s p L ret) (high : 256 < q) (sep : q+K ≤ p)
    (old : Resident s.mem q t) {j : ℕ} (hj : j ≤ 3+numberTicks L)
    {u : LinftySVP.Algorithm.State} (hu : u ∈ (run P j s).support) : Resident u.mem q t := by
  intro i
  apply Eq.trans _ (old i)
  apply h.call.writes.frame _ hj _ hu
  simp only [arguments, numberWrites, descriptors, Draw.writes, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, mem_rg]
  omega

end CVPRelease.TapeRAM
