import ExactCVP.ReleaseCorrFrame
import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseCorrBatchCost
import ExactCVP.ReleaseCorrBatchTests

/-!
# Runtime batch of capped corrections

`program e` is a relocatable 173-instruction image. It reads the input
base, row count and output base from 100, 101 and 102. Register 19 supplies
the dimension, 24 the resident point pointer and 28 the natural capacity.
The return count is in 107. The program needs no initialized scratch.

* `run_batch` returns a single `Execution`. The theorem `run_framed` below
  expands the common observations directly in caller parameters.
* `copy_runs`, `load_runs` and `emit_runs` certify the structured RAM texts.
  `one_root` links them around the resident caller at entry + 20.
* `Execution.visit_at` selects an occurrence in the physical run. Its
  `Visit.parts` retains both local `PrefixIn` proofs and the real
  `Invocation`, including every-prefix gap protection.
* `Execution.fixed` and `Execution.frame_both` describe the two frames
  throughout execution. The output write bound uses the actual survivors.
* `inputWidth_le`, `Params.unit_eq` and `Execution.cost` expose the size
  parameters and elapsed-time bound. The copy allowance is linear in n.
* `dirty_batch`, `empty_batch`, `Execution.all_fail`, `Execution.zero_cap`,
  `zero_columns` and `mixed_batch` cover dirty and boundary cases.
-/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State run space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open CVPBase.Distance.Rows (Layout)
open Spec (Coeff Basis)

variable {m n p q base cp up cap : ℕ} {l : Layout}
    {B : Basis m n} {t : Fin m → ℚ} {c : Coeff n} {us R : List (Coeff n)}
    {P : Program} {s : State}

/-- Return from an arbitrary placement in a host program. Both intervals
may abut the arena. Counters, backup, actual dense table, time and frames
all refer to the same path. No cap-specific program or row witnesses are
needed. The backing descriptor is fixed even during a scoring pass. -/
theorem run_framed (place : At P s.pc (program s.pc)) (live : s.halted = false)
    (ready : Correction.Ready B t c us l base cp up s.mem) (high : 258 ≤ base)
    (room : base+Correction.count us+9 < l.coeff) (fuel : s.mem 28 = ↑cap)
    (args : Args p R.length q s.mem) (buf : Buffers base p q R.length n)
    (input : Rows s.mem p R) :
    let d := params B t us l base cp up cap R s.pc
    let ys := CleanList.survivors B t us R cap
    let E := d.footprint q (ys.length*n)
    ∃ k z, Execution d P p q R s z k ∧
      run P k s = PMF.pure z ∧ z.pc = s.pc+173 ∧ z.halted = false ∧
      z.mem 107 = ↑ys.length ∧ z.mem 106 = ↑(q+ys.length*n) ∧ Rows z.mem q ys ∧
      z.mem 28 = ↑cap ∧ (∀ i, 18 ≤ i → i ≤ 28 → z.mem i = s.mem i) ∧
      (∃ c', Correction.Ready B t c' us l base cp up z.mem) ∧
      WritePrefix P s k E ∧ SameOutside E s.mem z.mem ∧
      PrefixBounds P s k d.cells d.operandBound ∧
      k ≤ 7 + R.length*(d.callSteps + (16*n+22)) ∧
      z.time ≤ s.time + (7*d.unit + R.length*(d.callTime + (16*n+22)*d.unit)) ∧
      z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) ∧
      ∀ j ≤ k, ∀ y ∈ (run P j s).support,
        y.halted = false ∧
        y.time ≤ s.time + (R.length+1)*(d.callTime + (16*n+22)*d.unit) ∧
        Args p R.length q y.mem ∧ Rows y.mem p R ∧
        (∀ b ≤ 7, y.mem (base+Correction.count us+b) = s.mem (base+Correction.count us+b)) ∧
        SameOutside E s.mem y.mem ∧
        (∀ i, 30 ≤ i → i < base → (i < 103 ∨ 113 ≤ i) → i ≠ 256 →
          (i < q ∨ q+ys.length*n ≤ i) → y.mem i = s.mem i) ∧
        ∀ i, cp+n ≤ i → y.mem i = s.mem i := by
  intro d ys E
  obtain ⟨k, z, r⟩ := run_batch place live ready high room fuel args buf input
  have eq : ys = d.survivors R := CleanList.survivors_eq B t us R cap
  have count : z.mem 107 = ↑ys.length := r.dense.1
  have cursor : z.mem 106 = ↑(q+ys.length*n) := r.dense.2.1
  have table : Rows z.mem q ys := r.dense.2.2
  refine ⟨k, z, r, r.law, r.pc, r.live, count, cursor, table, r.ready.fuel, r.registers,
    r.ready.ready, ?_, ?_, r.addresses, r.cost.1, r.cost.2.1, r.peak, ?_⟩
  · unfold E
    rw [eq]
    exact r.writes
  · unfold E
    rw [eq]
    exact r.frame
  · intro j le y hy
    have fixed := r.fixed le hy
    refine ⟨(r.during le hy).1, r.cost.2.2 j le y hy, fixed.2.1, fixed.2.2, fixed.1, ?_⟩
    unfold E
    rw [eq]
    exact r.frame_both le hy

end CVPRelease.CorrBatch

#print axioms CVPRelease.CorrBatch.initOps
#print axioms CVPRelease.CorrBatch.initText
#print axioms CVPRelease.CorrBatch.startOps
#print axioms CVPRelease.CorrBatch.wordOps
#print axioms CVPRelease.CorrBatch.copyText
#print axioms CVPRelease.CorrBatch.consumeOps
#print axioms CVPRelease.CorrBatch.loadText
#print axioms CVPRelease.CorrBatch.testOps
#print axioms CVPRelease.CorrBatch.advanceOps
#print axioms CVPRelease.CorrBatch.acceptText
#print axioms CVPRelease.CorrBatch.emitText
#print axioms CVPRelease.Correction.caller
#print axioms CVPRelease.CorrBatch.body
#print axioms CVPRelease.CorrBatch.loop
#print axioms CVPRelease.CorrBatch.program
#print axioms CVPRelease.CorrBatch.program_length
#print axioms CVPRelease.CorrBatch.program_clean
#print axioms CVPRelease.CorrBatch.copy_runs
#print axioms CVPRelease.CorrBatch.load_runs
#print axioms CVPRelease.CorrBatch.emit_runs
#print axioms CVPRelease.CorrBatch.invoke
#print axioms CVPRelease.CorrBatch.one_root
#print axioms CVPRelease.CorrBatch.run_loop
#print axioms CVPRelease.CorrBatch.run_batch
#print axioms CVPRelease.CorrBatch.run_framed
#print axioms CVPRelease.CorrBatch.Execution.visit_at
#print axioms CVPRelease.CorrBatch.Execution.dense
#print axioms CVPRelease.CorrBatch.Execution.registers
#print axioms CVPRelease.CorrBatch.Execution.fixed
#print axioms CVPRelease.CorrBatch.Execution.frame_both
#print axioms CVPRelease.CorrBatch.Execution.during
#print axioms CVPRelease.CorrBatch.inputWidth_le
#print axioms CVPRelease.CorrBatch.Params.unit_eq
#print axioms CVPRelease.CorrBatch.Params.cost_eq
#print axioms CVPRelease.CorrBatch.Params.linear
#print axioms CVPRelease.CorrBatch.Execution.count_width
#print axioms CVPRelease.CorrBatch.Execution.cost
#print axioms CVPRelease.CorrBatch.dirty_batch
#print axioms CVPRelease.CorrBatch.empty_batch
#print axioms CVPRelease.CorrBatch.Execution.zero_cap
#print axioms CVPRelease.CorrBatch.Execution.all_fail
#print axioms CVPRelease.CorrBatch.Execution.zero_dimension
#print axioms CVPRelease.CorrBatch.Execution.no_moves
#print axioms CVPRelease.CorrBatch.zero_columns
#print axioms CVPRelease.CorrBatch.mixed_batch
