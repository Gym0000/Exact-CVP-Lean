import ExactCVP.ReleaseCorrBatchSegment

/-! # The real correction site and the identity of an accepted record -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State run bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered (AtSteps)
open RSA.RAM.Lib.Compose (Runs)
open Edge (RowAt)
open Spec (Coeff)
open Correction (count)

variable {m n p q a k : ℕ} {d : Params m n} {P : Program} {s z : State} {x : Coeff n}

/-- One call at the common site. The strengthened frame includes every
clock of the real execution, including the spill and two reloads. -/
structure Invocation (d : Params m n) (P : Program) (x : Coeff n) (s z : State) (k : ℕ) : Prop
    extends Correction.Execution P s d.B d.t x d.us d.l d.base d.cp d.up d.cap k z
      d.cells d.g d.v d.addr where
  entry : s.pc = d.callPC
  code : At P s.pc (Correction.caller s.pc)
  loaded : d.ready x s.mem
  capacity : s.mem 28 = ↑d.cap
  locations : WritePrefix P s k d.arena
  avoids : AtSteps P k s (CorrFrame.Avoids d.base)
  throughout : ∀ j ≤ k, ∀ y ∈ (run P j s).support,
    SameOutside d.arena s.mem y.mem ∧
    (∀ i, 30 ≤ i → i < d.base → y.mem i = s.mem i) ∧
    (∀ i, d.cp+n ≤ i → y.mem i = s.mem i)

theorem invoke (live : s.halted = false) (entry : s.pc = d.callPC)
    (code : At P d.callPC (Correction.caller d.callPC))
    (loaded : d.ready x s.mem) (capacity : s.mem 28 = ↑d.cap)
    (spill : d.base+count d.us+9 < d.l.coeff)
    (hx : ∀ i, bits (x i) ≤ d.v) (hu : ∀ y ∈ d.us, ∀ i, bits (y i) ≤ d.v) :
    ∃ k z, Invocation d P x s z k := by
  rw [← entry] at code
  obtain ⟨k, z, r, wr, _, avoids, _, _, frames⟩ :=
    CorrFrame.run_framed code live loaded spill capacity
  have charge := r.segments.execution (v := d.v) (A := d.addr) (cells := d.cells)
    loaded (Correction.wire_words ..) (Correction.coeff_le hx hu) (by rw [entry]) le_rfl
  exact ⟨k, z, charge, entry, code, loaded, capacity, wr, avoids, frames⟩

namespace Invocation

variable (call : Invocation d P x s z k)
include call

theorem segment : Segment d P s z k d.callSteps d.callTime d.arena := by
  refine ⟨call.law, call.live, call.steps, call.time, call.locations, ?_⟩
  exact fun j hj y hy live i get =>
    (call.operands j hj y hy live i get).mono le_rfl (le_max_left ..)

/-- In particular every cursor and every previously emitted row survives
all the way through the call, even while the resident scorer uses 28. -/
theorem cursors {b : ℕ} (high : 258 ≤ d.base) (c : Cursors p b q a s.mem)
    {j : ℕ} {y : State} (le : j ≤ k) (hy : y ∈ (run P j s).support) :
    Cursors p b q a y.mem :=
  c.keep (fun i _ _ => (call.throughout j le y hy).2.1 i (by omega) (by omega))

theorem accepted {y : Coeff n} (ok : d.result x = some y) : d.terminal x = y := by
  have h : CVP.ResidentFuel.result n d.cp z.mem = some y := call.outcome.trans ok
  have tag : z.mem 3 = 0 := by
    have ht : z.mem 3 = if d.result x = none then -1 else 0 := call.tag
    simpa [ok] using ht
  rw [CVP.ResidentFuel.result, ite_eq_left tag] at h
  exact call.current.symm.trans (Option.some.inj h)

theorem emit {b : ℕ} (cur : Cursors p b q a z.mem)
    (lo : 258 ≤ q) (sep : q+n ≤ d.cp) (ha : a ≤ d.N)
    (hx : ∀ i, bits (x i) ≤ d.v) (hu : ∀ y ∈ d.us, ∀ i, bits (y i) ≤ d.v) :
    let out := (d.result x).toList
    Runs d.window emitText z.mem (emitTicks n) (emitSet q (out.length*n))
      (fun v => Cursors p b (q+out.length*n) (a+out.length) v ∧ Rows v q out) := by
  have src := call.next.input.source
  exact emit_runs (o := d.result x) cur src.header.cols src.pointAddr lo sep
    d.window_end (d.window_rows ha) call.tag
    (fun y hy => (call.accepted hy) ▸ (show RowAt z.mem d.cp (d.terminal x) from src.current))
    (fun y hy => (call.accepted hy) ▸ d.window_terminal hx hu)

end Invocation
end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.invoke
#print axioms CVPRelease.CorrBatch.Invocation.emit
