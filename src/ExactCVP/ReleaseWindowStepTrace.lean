import ExactCVP.ReleaseWindowStepAccess

/-! # The actual embedded search and the handoff on the same host trajectory -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

variable {entry z : State} {P : Program} {L : ℕ} {xs : Fin (n-h) → ℚ}

/-- The trace starts at the caller. At tick 15 the nested placement
includes both scans at every visit, the strict fold, and the metering
of that 110-instruction subprogram. The final log starts just after it. -/
structure Trace (a h : ℕ) (C : Cache n) (p : Fraction) (xs : Fin (n-h) → ℚ) (s : ℚ)
    (P : Program) (entry start last : State) (L : ℕ) : Prop where
  setupReads : Chunks.Follows P entry (setupLog a n C.denominator)
  beginRun : run P 15 entry = PMF.pure start
  beginPC : start.pc = entry.pc + 15
  beginLive : start.halted = false
  ready : Ready a h C p start.mem
  code : At P start.pc (PickLoop.program start.pc)
  loop : PickLoop.Placed (pivots C h) (descriptor a n h) (argument p C.denominator)
    (fun j => xs j * (C.denominator : ℚ)^2) (s * (C.denominator : ℚ)^2) n P start last L
  endRun : run P (15 + PickLoop.fuel xs s n) entry = PMF.pure last
  endPC : last.pc = entry.pc + 125
  endLive : last.halted = false
  chosen : Chosen a h C p xs s last.mem
  reads : Chunks.Follows P last (tailLog a h C xs s)

theorem trace (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (x : Input a h (cache D X y) p entry.mem)
    (live : entry.halted = false) (here : At P entry.pc (program entry.pc))
    (limit : entry.pc+154 ≤ L) :
    ∃ start last, Trace a h (cache D X y) p (Pick.suffixData (gsLengthSq A) h) s
      P entry start last L := by
  let l := tight a h (cache D X y) p
  have loc : At P entry.pc (fragment ctl (lowered text) entry.pc) := here
  have first : At P entry.pc (fragment ctl (lowered setup) entry.pc) := loc.first.first
  have reads := setup_accesses l high hh x P entry rfl live first
  obtain ⟨u, path, data, fr, _⟩ := setup_exact l high hh x
  obtain ⟨start, mem, pc, alive, go⟩ := path entry rfl
  subst u
  have pc₁ : start.pc = entry.pc+15 := pc
  have call : At P start.pc (PickLoop.program start.pc) := by
    rw [pc]
    exact loc.first.second
  have hp := (positivePair_spec hs val).1.scaled rep.pos
  obtain ⟨last, ans, exec⟩ := PickLoop.placed hn (separated high n h)
    (fun j => (pivot rep full h j).1) hp data.src (alive live)
  have placed := exec P call L (by omega)
  have pc₂ : last.pc = entry.pc+125 := by
    rw [placed.execution.pc, PickLoop.text_size, pc₁]
  have beginRun := (go P live first L (by change entry.pc+15 ≤ L; omega)).run
  have mid := placed.execution.span.run
  have inv := invariant rep full hs h
  rw [inv.fuel] at mid
  have f := placed.execution.frame
  have chosen : Chosen a h (cache D X y) p (Pick.suffixData (gsLengthSq A) h) s last.mem :=
    ⟨x.frame high (((fr.mono setup_sub).trans (f.mono loop_sub)).mono search_sub),
      (f _ (by simp [PickLoop.mem_writes])).trans data.scale,
      (f _ (by simp [PickLoop.mem_writes])).trans data.num, unscale inv ans⟩
  refine ⟨start, last, reads, beginRun, pc₁, alive live, data, call, placed, ?_, pc₂,
    placed.execution.live, chosen, ?_⟩
  · rw [LinftySVP.Algorithm.run_add, beginRun, PMF.pure_bind, mid]
  · apply tail_accesses l high chosen P last rfl placed.execution.live
    rw [pc₂]
    exact loc.second

/-- On a full cut, every instruction after the search, including the jump
back to the continuation, is free of indirect accesses. -/
theorem Trace.exhausted {start last : State}
    (tr : Trace a h C p xs s P entry start last L) (eq : cut xs s n = n-h) :
    Chunks.Follows P last [none, none, none, none, none] := by
  have r := tr.reads
  rw [tailLog, dite_eq_right (not_lt.mpr eq.ge)] at r
  exact r

theorem Trace.proper {start last : State}
    (tr : Trace a h C p xs s P entry start last L) (ht : cut xs s n < n-h) :
    Chunks.Follows P last
      ([none,none] ++ advanceLog a C (Pick.offset h ⟨cut xs s n, ht⟩)) := by
  have r := tr.reads
  rw [tailLog, dite_eq_left ht] at r
  exact r

#print axioms trace
#print axioms Trace.exhausted
#print axioms Trace.proper

end CVPRelease.WindowStep
