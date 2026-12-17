import ExactCVP.ReleaseBasisGridCalls

/-! # An arbitrary live placement with its actual instruction bill -/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

open LinftySVP.Algorithm (WellFormed run_add)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {P : Program} {j k : ℕ} {x z q : State}

/-- A single return with all intermediate calls in this very host.
The parameter k counts executed instructions, not the fuel bound. -/
structure Execution (P : Program) (x z : State) (k : ℕ) (c : Schedule) (L : ℕ) (a : Bases)
    (X : Data m n) (y : Column m) (D : ℤ) (A : Basis m n) (t : Fin m → ℚ) (w : ℕ) : Prop where
  start : Start c L a X y D A t w x.mem
  liveIn : x.halted = false
  site : At P x.pc (program x.pc)
  path : ExactRun (window a m n w) text x.mem z.mem k (writes a m n (Grid.entryBits A))
  measured : k ≤ fieldTicks m n w + gridTicks m n (Grid.entryBits A)
  fuel : k ≤ ticks m n w
  physical : GramRAM.Placed (window a m n w) P x z text k (writes a m n (Grid.entryBits A))
    (Result c L a X y D A w x.mem)
  bill : DenomRAM.Billed P x z k
  calls : ∃ r p u b d j log, k = duration m n j log.length ∧
    Calls P x z c L a X y D A w r p u b d j log

theorem Trace.placed {r p u b d : Memory} {log : Edge.Log}
    (tr : Trace c L a X y D A w x.mem r p u b d v j log)
    (h : Start c L a X y D A t w x.mem)
    (live : x.halted = false) (here : At P x.pc (program x.pc)) :
    ∃ z, z.mem = v ∧ Execution P x z (duration m n j log.length) c L a X y D A t w := by
  obtain ⟨z, mem, pc, alive, span⟩ := tr.path.steps x rfl
  subst v
  have host : GramRAM.Placed (window a m n w) P x z text (duration m n j log.length)
      (writes a m n (Grid.entryBits A)) (Result c L a X y D A w x.mem) :=
    ⟨pc, alive live, tr.result h.layout, tr.path.frame, tr.path.writes P x rfl live here,
      span P live here⟩
  obtain ⟨r', p', u', b', d', calls⟩ := tr.calls live here host.run_eq
  exact ⟨z, rfl, h, live, here, tr.path, tr.measured, tr.bound h.bound, host,
    QueryRAM.billed tr.path deterministic live here host.run_eq host.live,
    r', p', u', b', d', j, log, rfl, calls⟩

theorem placed (h : Start c L a X y D A t w x.mem)
    (live : x.halted = false) (here : At P x.pc (program x.pc)) :
    ∃ z k, Execution P x z k c L a X y D A t w := by
  obtain ⟨_, _, _, _, _, _, _, _, tr⟩ := trace h
  obtain ⟨z, _, ex⟩ := tr.placed h live here
  exact ⟨z, _, ex⟩

namespace Execution
variable (h : Execution P x z k c L a X y D A t w)
include h

theorem result : Result c L a X y D A w x.mem z.mem := h.physical.result
theorem law : run P k x = PMF.pure z := h.physical.run_eq
theorem live : z.halted = false := h.physical.live
theorem pc : z.pc = x.pc + 347 := h.physical.pc
theorem frame : SameOutside (writes a m n (Grid.entryBits A)) x.mem z.mem :=
  h.path.frame

theorem restored :
    SameOutside (writes a m n (Grid.entryBits A) \ indexRegs) x.mem z.mem :=
  final_frame h.frame h.result

theorem library : Runs (window a m n w) text x.mem k (writes a m n (Grid.entryBits A))
    (fun u => u = z.mem ∧ Result c L a X y D A w x.mem u) :=
  h.path.runs ⟨rfl, h.result⟩

theorem inside (hj : j < k) (hq : q ∈ (run P j x).support) :
    x.pc ≤ q.pc ∧ q.pc < x.pc+347 :=
  Decode.confined h.path.steps h.liveIn h.site hj hq

theorem bounds :
    PrefixBounds P x k (frontier a m n w) ((window a m n w).env (x.pc+347)).width :=
  (h.physical.span _ le_rfl).prefix

theorem time : z.time ≤ x.time + fee a m n w x.pc k := by
  rw [fee_eq]
  exact h.physical.time_bound le_rfl

theorem polynomial : z.time ≤ x.time + timePoly m n w a.free.size x.pc.size :=
  h.time.trans (Nat.add_le_add_left (fee_poly h.fuel) _)

theorem peak (wf : WellFormed x) : z.peak ≤ x.peak + 2*timePoly m n w a.free.size x.pc.size := by
  have cost := h.polynomial
  have mem : z ∈ (run P k x).support := by rw [h.law]; simp
  have := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P k x z wf mem
  omega

theorem prefix_at (hj : j ≤ k) (hq : q ∈ (run P j x).support) :
    q.halted = false ∧ PrefixFrame a m n (Grid.entryBits A) x.mem q.mem ∧
    GramRAM.Packed q.mem a.cols X y ∧ q.time ≤ x.time + timePoly m n w a.free.size x.pc.size ∧
    ∀ i, q.mem i = x.mem i ∨ bits (q.mem i) ≤ timePoly m n w a.free.size x.pc.size := by
  have fr := prefix_frame h.start (h.physical.frame_at hj hq)
  have words := QueryRAM.prefix_word h.law h.polynomial hj hq
  exact ⟨h.physical.live_at hj hq, fr, fr.packed h.start.layout h.start.packed,
    (words 0).1, fun i => (words i).2⟩

theorem resume (fuel : ℕ) : run P (k+fuel) x = run P fuel z := by
  rw [run_add, h.law, PMF.pure_bind]

end Execution

#print axioms Trace.placed
#print axioms placed
#print axioms Execution.result
#print axioms Execution.law
#print axioms Execution.live
#print axioms Execution.pc
#print axioms Execution.frame
#print axioms Execution.inside
#print axioms Execution.bounds
#print axioms Execution.library
#print axioms Execution.restored
#print axioms Execution.time
#print axioms Execution.polynomial
#print axioms Execution.peak
#print axioms Execution.prefix_at
#print axioms Execution.resume

end CVPRelease.BasisGrid
