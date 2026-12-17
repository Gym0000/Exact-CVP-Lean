import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseTabAllocate
import ExactCVP.ReleaseProjectForest
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseAuxFinishHandoff
import ExactCVP.ReleaseAuxFinishBackEdge

/-!
# Physical return from a repeated auxiliary forest

`physical` starts at the original score bank. Register 113 holds F and
150 holds the current index. The first 24 instructions store the eight
signed words in order at F through F+7. Ten more instructions set 113 and
146 to F+8 and install the auxiliary arguments, including confidence six.
The original 87-instruction setup precedes the single installed tree site.

The one-tree hypothesis `Tree` is `ForestLoop.Single` at that very site,
with the exact memory produced by the initializer. The only required
zero tail starts at the end of the raw reservation. In particular the
initializer can overwrite dirty cells and the reservation can have gaps.
The selected table is for the complete ordered list of actual roots.

* `initialize_at`, `init_runs`, `boot` and `save_boundary` describe entry.
* `placed`, `finish` and `finish_run` start at a completed loop. The 485
  instructions use register 118 for the eight loads and run the original
  allocator. `Execution` contains the exact path, bill and operand trace.
* `execute_any` accepts an arbitrary tree law with bounded supported roots.
  `execute_raw` derives that bound from the reader for any count. `execute`
  identifies the selected law at the actual cover repetition count.
* `launch` and `Launch.round_trip` give the intermediate states, per-tick
  observations, exact ticks and branch-local prices on the same host.
  `release_auto` removes the need to supply a width and `emit` specializes
  the call to the actual child reader of `RecPlan.emit`.
* `Published.table` and `Published.selection` describe the row cells, the
  inclusive score window and the increasing last-occurrence IDs.
  `Execution.price`, `completion_poly` and `Execution.spaceTrace` separate
  the linear count factor from bit costs and additive space.

Module dependency order by suffix: Operands, Block, Layout, Return,
Frame, Law, Loop, Init, Boot, Launch, Caller, Access, Cost, Handoff,
Fixture, Boundary, EdgeCases, BackEdge, then this entry.
-/

namespace CVPRelease.AuxFinish
open LinftySVP.Algorithm (Memory Program State run bits)
open LinftySVP.Algorithm.Structured (At)
open ForestLoop (Kernel cursor)
open Spec (Coeff)
open Front (Bits)
open CVP CVP.IntegerAveraging
open CVPRelease.Flow (Exit)
open FlagImage (Stage)

variable {m l F i step unit W B : ℕ} {P : Program} {s : State} {body : Kernel}
    {D : Problem m l} {sample : Bits B → Coeff l} {ν : PMF (Exit (List (Coeff l)))}

/-- Both results on one tape. This joint statement retains correlations
even when several different input lists select the same output. -/
theorem Complete.tape
    (h : Complete P body (batch D.c.n₀ l i F) D F i step unit W sample s ν) :
    let k := (batch D.c.n₀ l i F).j
    let w := Regime.pad D.c.n₀
    let b := confidence D.c.n₀
    let R := Cover.repetitions l w b
    ν.map (readPair l) =
      (Poisson.uniform (TableRows.Tape l k w B R)).map (fun tape =>
        (TableRows.raw (TableRows.standardOrder l) k w R sample tape,
         TableRows.buildAt D.A D.t D.qSq D.c.n₀ k w b sample tape)) := by
  rw [h.pair,batch_count,rawLaw,PMF.map_comp]
  rfl

/-- Public handoff from an arbitrary live placement. Every supported
exit retains both actual lists. All operand bounds on the raw and
selected rows count magnitude bits with one further bit for the sign. -/
theorem physical (input : Input D F i s.mem) (pos : 0 < D.c.n₀) (live : s.halted = false)
    (tail : Guest.Clean (ForestArgs.emitArgs D.c.n₀ l i (F+8)).frontier s.mem)
    (hs : ∀ seed, Edge.Fits W (sample seed))
    (site : At P s.pc (fullProgram body s.pc))
    (single : Tree P body D F i step unit sample s) :
    let t := batch D.c.n₀ l i F
    let endPC := s.pc + (fullProgram body s.pc).length
    let cost := fullClock body t F s.pc m i D.c.n₀ (D.width []) W step unit
    let p := buildLaw D t.j (Regime.pad D.c.n₀) (confidence D.c.n₀) sample
    ∃ ν, Complete P body t D F i step unit W sample s ν ∧
      Stage P s cost p (Published D s.mem F t.start (t.last step) endPC) ν ∧
      ν.map (fun y => TrimRAM.readRows l y.state.mem) = p ∧
      (∀ N ≥ cost, run P N s = ν.bind (fun y => run P (N-y.ticks) y.state)) ∧
      ∀ y ∈ ν.support,
        let z := y.state
        let xs := AppendRoots.readback l z.mem
        let zs := y.value
        z ∈ (run P y.ticks s).support ∧ y.ticks ≤ cost ∧ z.time ≤ s.time + cost ∧
        z.pc = endPC ∧ z.halted = false ∧ Kept F s.mem z.mem ∧
        D.Saved F z.mem ∧ zs = D.select xs ∧ zs.Nodup ∧ zs.Sublist xs ∧
        (∀ x ∈ xs, ∀ j, bits (x j) + 1 ≤ W+1) ∧
        (∀ x ∈ zs, ∀ j, bits (x j) + 1 ≤ W+1) ∧
        TrimRAM.readRows l z.mem = zs ∧ z.mem 41 = (zs.length : ℤ) ∧
        Edge.TableAt z.mem (z.mem 218).toNat zs.get ∧
        z.mem 113 = (cursor z : ℤ) ∧ Guest.Clean (cursor z) z.mem ∧
        cursor z ≤ F + (8 + growth t step) ∧
        ∃ G, t.start ≤ G ∧ G ≤ t.last step ∧
          z.mem 218 = (TabAllocate.output G xs.length l : ℤ) ∧
          cursor z = G + xs.length*(2*l+3) ∧ D.Handoff (F+8) G xs z.mem := by
  obtain ⟨ν,h⟩ := release input pos live tail hs site single
  refine ⟨ν,h,h.stage,h.selected,h.stage.segment.resume,?_⟩
  intro y hy
  obtain ⟨out,time⟩ := h.stage.post y hy
  obtain ⟨nd,sub,_,_⟩ := out.selection
  obtain ⟨G,lo,hi,rows⟩ := out.actual
  have fit := h.roots_fit y hy
  exact ⟨h.stage.segment.physical y hy,h.stage.segment.bounded y hy,time,out.pc_eq,out.live,
    out.kept,out.saved,out.order,nd,sub,fun x hx j => Nat.add_le_add_right (fit x hx j) 1,
    fun x hx j => Nat.add_le_add_right (fit x (sub.subset hx) j) 1,
    out.read,out.count,out.cells,out.free,out.clean,h.growth_bound y hy,
    G,lo,hi,rows.ptr,Int.ofNat_inj.mp (out.free.symm.trans rows.free),rows⟩

/-- A consuming stage starts on the exact returned state, with the list
indexed by the physical count and table pointer. No new sampling of the
forest or initialization of the machine is involved. -/
theorem Complete.consume {α : Type} {t : ForestLoop.Batch} {fee : ℕ}
    (h : Complete P body t D F i step unit W sample s ν)
    (law : List (Coeff l) → PMF α) (post : α → State → Prop)
    (next : ∀ y ∈ ν.support,
      Published D s.mem F t.start (t.last step) (s.pc+(fullProgram body s.pc).length)
        y.value y.state →
      ∃ μ, Stage P y.state fee (law (TrimRAM.readRows l y.state.mem)) post μ) :
    ∃ μ, Stage P s (fullClock body t F s.pc m i D.c.n₀ (D.width []) W step unit + fee)
      ((buildLaw D t.j (Regime.pad D.c.n₀) (confidence D.c.n₀) sample).bind law) post μ := by
  apply h.stage.follow
  intro y hy out
  have result := next y hy out
  rw [out.read] at result
  exact result

-- Executable code, relocations and arithmetic budgets.
#print axioms put
#print axioms get
#print axioms series
#print axioms save
#print axioms restore
#print axioms repack
#print axioms initText
#print axioms initProgram
#print axioms bootText
#print axioms bootProgram
#print axioms TabAllocate.caller
#print axioms caller
#print axioms program
#print axioms ForestLoop.code
#print axioms loopProgram
#print axioms fullProgram
#print axioms clock
#print axioms initClock
#print axioms bootClock
#print axioms loopCost
#print axioms fullClock
#print axioms growth
#print axioms poly

-- Physical calls, proofs of composition and end-to-end tests.
#print axioms init_runs
#print axioms initialize_at
#print axioms Booted.runs
#print axioms restore_reads
#print axioms finish_run
#print axioms finish
#print axioms Execution.price
#print axioms Execution.spaceTrace
#print axioms supported_roots
#print axioms execute_any
#print axioms execute_raw
#print axioms execute
#print axioms launch
#print axioms Launch.round_trip
#print axioms release
#print axioms release_auto
#print axioms emit
#print axioms Published.table
#print axioms Published.selection
#print axioms Complete.tape
#print axioms physical
#print axioms Complete.consume
#print axioms Test.reserve
#print axioms Test.relocated
#print axioms Test.empty
#print axioms Test.zero_stride
#print axioms Test.negative
#print axioms Test.sixteen
end CVPRelease.AuxFinish
