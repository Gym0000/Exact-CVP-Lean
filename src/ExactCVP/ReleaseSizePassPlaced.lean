import ExactCVP.ReleaseSizePassCost

/-! # Placement, prefix frames and the paid execution interface -/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {s y : Mem} {n w a d k : ℕ} {C : Table n}

variable {L : ℕ} {P : Code} {x z : MachineState}

/-- The clean-tail convention, expressed directly on machine memory. -/
abbrev Guest.Clean (d : ℕ) (s : Mem) : Prop := ∀ r, d ≤ r → s r = 0

/-- Caller-visible frame at any prefix, including the return. -/
structure Kept (d n : ℕ) (s y : Mem) : Prop where
  frame : SameOutside (writes d n) s y
  bank : ∀ r, 240 ≤ r → r ≤ 255 → y r = s r
  below : ∀ r, 256 < r → r < d → y r = s r
  tail : ∀ r, d+n*n+n ≤ r → y r = s r

theorem kept (hd : 258 ≤ d) (fr : SameOutside (writes d n) s y) : Kept d n s y := by
  obtain ⟨regs, high⟩ := preserved fr hd
  exact ⟨fr, regs, fun r hr h => high r hr (.inl h), fun r hr => high r (by omega) (.inr hr)⟩

theorem Kept.clean (h : Kept d n s y) (clean : Guest.Clean d s) :
    Guest.Clean (d+n*n+n) y :=
  fun r hr => (h.tail r hr).trans (clean r (by omega))

structure Result (a d w : ℕ) (C : Table n) (s y : Mem) : Prop
    extends Written a d w C y, Kept d n s y

/-- In any enclosing program the distinguished clock, write prefix,
observations and postcondition all describe one returning execution. -/
structure Returned (W : Window) (L : ℕ) (P : Code) (x z : MachineState)
    (a d w : ℕ) (C : Table n) : Prop where
  next : z.pc = x.pc + 91
  live : z.halted = false
  span : Span W L P x z (passTicks n)
  writesAt : WritePrefix P x (passTicks n) (writes d n)
  frames : ∀ k ≤ passTicks n, ∀ u ∈ (execute P k x).support, Kept d n x.mem u.mem
  trace : Chunks.Follows P x (passLog a d C)
  result : Result a d w C x.mem z.mem

theorem pass_placed (l : Layout W a d n) (h : Input a d C x.mem) (fit : FitsTable w C)
    (width : BackRAM.width n w n ≤ (W.env 0).width)
    (live : x.halted = false) (code : At P x.pc (passProgram x.pc)) (limit : x.pc+91 ≤ L) :
    ∃ z, Returned W L P x z a d w C := by
  obtain ⟨_, path, done⟩ := pass_exact l h fit width
  obtain ⟨z, pc, running, res, span, _, wr, fr⟩ :=
    path.placed (post := Result a d w C x.mem) ⟨done, kept l.dest path.frame⟩
      P x rfl live code L limit
  exact ⟨z, pc, running, span, wr, fun k hk u hu => kept l.dest (fr k hk u hu),
    path.accesses P x rfl live code, res⟩

/-- The window ends just past scratch. Only the bit lengths of the
caller addresses occur in the polynomial bounds. -/
structure Paid (P : Code) (x z : MachineState) (a d w : ℕ) (C : Table n) : Prop
    extends Returned (window d n w) (x.pc+91) P x z a d w C where
  run_eq : execute P (passTicks n) x = PMF.pure z
  words : LinftySVP.Algorithm.LinkedBounds.PrefixBounds P x (passTicks n)
    (d+n*n+n) (wordPoly n w d.size x.pc.size)
  ticks : passTicks n = tickPoly n
  unit : (window d n w).unit (x.pc+91) ≤ unitPoly n w d.size x.pc.size
  charge : (window d n w).unit (x.pc+91) * passTicks n ≤ pricePoly n w d.size x.pc.size
  time : z.time ≤ x.time + pricePoly n w d.size x.pc.size

/-- No upper bound on old scratch, output, control, or unrelated words. -/
theorem pass_paid (hi : 258 ≤ a) (gap : a+n*n ≤ d) (h : Input a d C x.mem)
    (fit : FitsTable w C) (live : x.halted = false) (code : At P x.pc (passProgram x.pc)) :
    ∃ z, Paid P x z a d w C := by
  obtain ⟨z, path⟩ := pass_placed (layout hi gap) h fit (wide ..) live code le_rfl
  have charge := price_le gap w x.pc
  exact ⟨z, path, path.span.run, path.span.prefix.mono le_rfl (words_le gap w x.pc),
    ticks_eq _, unit_le gap w x.pc, charge, path.span.time.trans (Nat.add_le_add_left charge _)⟩

/-- From raw resident memory, without supplying the cache as an argument. -/
theorem pass_from_memory (hi : 258 ≤ a) (gap : a+n*n ≤ d)
    (dim : x.mem 230 = (n : ℤ)) (base : x.mem 231 = (a : ℤ)) (dest : x.mem 232 = (d : ℤ))
    (fit : Edge.RegionFits x.mem a (n*n) w) (live : x.halted = false)
    (code : At P x.pc (passProgram x.pc)) :
    ∃ z, Paid P x z a d w (Edge.tableView x.mem a n n) :=
  pass_paid hi gap ⟨dim, base, dest, fun _ _ => rfl⟩ fit.rows live code

/-- The tail past the published end stays clean even during the pass. -/
theorem pass_paid_clean (hi : 258 ≤ a) (gap : a+n*n ≤ d) (h : Input a d C x.mem)
    (fit : FitsTable w C) (clean : Guest.Clean d x.mem)
    (live : x.halted = false) (code : At P x.pc (passProgram x.pc)) :
    ∃ z, Paid P x z a d w C ∧ Guest.Clean (d+n*n+n) z.mem ∧
      ∀ k ≤ passTicks n, ∀ u ∈ (execute P k x).support, Guest.Clean (d+n*n+n) u.mem := by
  obtain ⟨z, paid⟩ := pass_paid hi gap h fit live code
  exact ⟨z, paid, paid.result.clean clean, fun k hk u hu => (paid.frames k hk u hu).clean clean⟩

#print axioms pass_placed
#print axioms pass_paid
#print axioms pass_from_memory
#print axioms pass_paid_clean

end CVPRelease.SizePass
