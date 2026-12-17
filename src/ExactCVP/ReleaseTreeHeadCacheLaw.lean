import ExactCVP.ReleaseTreeHeadCacheRun

/-! # Stopping the physical program at the actual end of each sampled path -/

namespace CVPRelease.TreeHead.Cached

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)
open ShearRAM (rowLen batchText batchWrites batchTicks)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open scoped ENNReal

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}
variable {w y : State} {j : ℕ} {out mid before ports ret : Maps (15*d) r → State}
    {lengths : Maps (15*d) r → ℕ}

def restTicks (q : Request d r D c) (j : ℕ) :=
  14 + (12 + (j + LeafPorts.ticks (LeafPorts.mass q)))

def ticks (a : Args) (q : Request d r D c) (j : ℕ) :=
  8 + (MatrixDraw.ticks (a.draw d r) + restTicks q j)

def restBound (a : Args) (q : Request d r D c) :=
  14 + (12 + (rowCost a q + (29+7*(2*q.xs.length.size + q.nOrig^3 + 3))))

def stepBound (a : Args) (q : Request d r D c) :=
  8 + (MatrixDraw.stepBound (15*d+r) a.j + restBound a q)

def restWrites (a : Args) (d r c : ℕ) :=
  Transfers.touched wire ∪ (setupWrites ∪ (rowWrites a d r c ∪ LeafPorts.writes))

def writes (a : Args) (d r c : ℕ) :=
  Transfers.touched save ∪ (MatrixDraw.writes (a.draw d r) ∪ restWrites a d r c)

/-- All prices use the placement of this text, independent of host length. -/
def timeBudget (a : Args) (q : Request d r D c) (pc : ℕ) :=
  let n := 15*d+r
  let w := width a q
  wiringCost a q pc + (ScheduleRAM.budget 12 (setupB a d r c)).time +
    ShearRAM.unitCost n w (w+2*n+5+(pc+273).size) * rowCost a q +
    LeafPorts.fee (LeafPorts.budget q (bases a d r c) a.k (pc+273))

noncomputable def exits (a : Args) (q : Request d r D c)
    (ret : Maps (15*d) r → State) (lengths : Maps (15*d) r → ℕ) :=
  (MatrixDraw.law d r).map fun M => Flow.Exit.mk M (ret M) (ticks a q (lengths M))

namespace Execution
variable (e : Execution a q P s t out mid before ports ret lengths)
include e

theorem time (M : Maps (15*d) r) : (ret M).time ≤ s.time + timeBudget a q s.pc := by
  have a₁ := ((e.setup M).paid.trans (Nat.add_le_add_right (e.timeWire M) _)).trans_eq
    (Nat.add_assoc ..)
  have a₂ := ((e.scan M).polynomial (pointerBits e.chart) (q.hk.trans (Nat.le_succ _))
    (e.placed M)).2.2.1
  rw [e.pcSetup,ShearRAM.batch_size] at a₂
  have a₃ := (e.leaf M).call.paid.cost
  rw [e.pcPorts] at a₃
  have h := (a₂.trans (Nat.add_le_add_right a₁ _)).trans_eq (Nat.add_assoc ..)
  exact (a₃.trans (Nat.add_le_add_right h _)).trans_eq (Nat.add_assoc ..)

theorem tailRun (M : Maps (15*d) r) :
    run P (restTicks q (lengths M)) (out M) = PMF.pure (ret M) := by
  have scan := ((e.scan M).placed P (e.placed M)).1
  rw [restTicks,show 14 = wire.length+1 from rfl,(e.second M).resume,(e.setup M).resume,
    run_add,scan,PMF.pure_bind]
  exact (e.leaf M).call.paid.returned

theorem tailWritten (M : Maps (15*d) r) :
    WritePrefix P (out M) (restTicks q (lengths M)) (restWrites a d r c) := by
  obtain ⟨scan,wr,_⟩ := (e.scan M).placed P (e.placed M)
  exact writePrefix_append (e.second M).run_eq
    (writePrefix_mono (e.second M).prefix_writes Finset.subset_union_left)
    (writePrefix_mono (writePrefix_append (e.setup M).run_eq
      (writePrefix_mono (e.setup M).prefix_writes Finset.subset_union_left)
      (writePrefix_mono (writePrefix_append scan
        (writePrefix_mono wr Finset.subset_union_left)
        (writePrefix_mono (e.leaf M).call.paid.stores Finset.subset_union_right))
        Finset.subset_union_right)) Finset.subset_union_right)

theorem frame (M : Maps (15*d) r) : SameOutside (writes a d r c) s.mem (ret M).mem := by
  have mem : ret M ∈ (run P (restTicks q (lengths M)) (out M)).support := by
    rw [e.tailRun]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  have tail := (e.tailWritten M).frame _ le_rfl _ mem
  intro i hi
  simp only [writes,Finset.mem_union,not_or] at hi
  exact (tail i hi.2.2).trans (((e.draw.drawn.result M).2.1 i hi.2.1).trans (e.copy.frame i hi.1))

theorem rest_le (M : Maps (15*d) r) : restTicks q (lengths M) ≤ restBound a q :=
  Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (e.scan M).count
    (LeafPorts.polynomial e.entry.valid.positive (bases a d r c) a.k 0).1) _) _

theorem segment : Flow.Segment P s (stepBound a q) (exits a q ret lengths) := by
  let ν (M : Maps (15*d) r) := PMF.pure (Flow.Exit.mk M (ret M) (restTicks q (lengths M)))
  have each (M) : Flow.Segment P (out M) (restBound a q) (ν M) := by
    have h := (Flow.at_entry P (ret M) M).prepend (e.tailRun M)
    rw [PMF.pure_map,Nat.add_zero] at h
    exact h.weaken (e.rest_le M)
  have joint := (e.draw.drawn.then_segment (ν := ν) each).prepend e.copy.run_eq
  have seg := joint.weaken (B := stepBound a q)
    (Nat.add_le_add_left (Nat.add_le_add_right (MatrixDraw.ticks_le _) _) _)
  simp only [ν,PMF.pure_map] at seg
  change Flow.Segment P s _ (((MatrixDraw.law d r).map (fun M =>
    Flow.Exit.after (MatrixDraw.ticks (a.draw d r))
      ⟨M,ret M,restTicks q (lengths M)⟩)).map (Flow.Exit.after 8)) at seg
  rw [PMF.map_comp] at seg
  exact seg

theorem stage :
    FlagImage.Stage P s (stepBound a q + timeBudget a q s.pc)
      (MatrixDraw.law d r) (Post a q s) (exits a q ret lengths) := by
  refine ⟨e.segment.weaken (Nat.le_add_right ..),?_,?_⟩
  · rw [exits,PMF.map_comp]
    exact PMF.map_id _
  · intro x hx
    obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact ⟨e.post M,(e.time M).trans (Nat.add_le_add_left (Nat.le_add_left ..) _)⟩

theorem observed :
    (exits a q ret lengths).map (fun x => (read d r x.state, MatrixDraw.readback d r x.state,
      x.state,x.ticks)) =
      (MatrixDraw.law d r).map (fun M => (M,MatrixDraw.material d r a.j M,ret M,
        ticks a q (lengths M))) := by
  rw [exits,PMF.map_comp]
  exact congrArg (PMF.map · (MatrixDraw.law d r)) (funext fun M =>
    Prod.ext (e.post M).readback (Prod.ext (e.post M).resident.joint rfl))

theorem probability (M : Maps (15*d) r) :
    (exits a q ret lengths).map (fun x => read d r x.state) M =
      ((2 : ℝ≥0∞)^(15*d*r))⁻¹ := by
  have obs : (exits a q ret lengths).map (fun x => read d r x.state) = MatrixDraw.law d r := by
    rw [exits,PMF.map_comp]
    exact (congrArg (PMF.map · (MatrixDraw.law d r)) (funext fun X =>
      (e.post X).readback)).trans (PMF.map_id _)
  rw [obs]
  exact MatrixDraw.law_apply M

theorem resume {n : ℕ} (hn : stepBound a q ≤ n) :
    run P n s = (MatrixDraw.law d r).bind fun M =>
      run P (n - ticks a q (lengths M)) (ret M) := by
  rw [e.segment.resume n hn,exits,PMF.bind_map]
  rfl

end Execution

#print axioms Execution.time
#print axioms Execution.frame
#print axioms Execution.segment
#print axioms Execution.stage
#print axioms Execution.observed
#print axioms Execution.probability
#print axioms Execution.resume
end CVPRelease.TreeHead.Cached
