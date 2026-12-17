import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseProjectForest
import ExactCVP.ReleaseRecPlan
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseLevelBits
import ExactCVP.ReleaseSpineLawFixture
import ExactCVP.ReleaseSpineLawPrefix

/-!
# Bottom-up law of all projected auxiliary tables

* `joint` and `finalTable` fold over adjacent pairs in the order returned
  by `SpineRAM.readBackwards`. The joint history is indexed in forward
  order by the frame that **uses** each table. Its last table is `[[]]`.
* `archive` independently instruments the local typed recursion.
  `archive_fst` and `plan_joint` hold for any lawful bit supply.
* `output` packages the PMF equalities for any confidence parameter.
  Use `Agreement.recover` for the actual typed joint result, `Agreement.table`
  for one marginal and `Agreement.forest` for a whole conditional forest.
  `joint_atom` also covers histories of probability zero.
* `RecPlan.build` passes its argument through unchanged. `release` covers
  both the literal argument 6 and the public forest argument
  `6 + Regime.logarithm n`. See `list_call` and `repetitions_lt`.
* `output_prefix` identifies the live table after any nonempty prefix of
  the backward reads. `prefix_forest` gives the next conditional law.
  `sweep_induction`, `matches_of_typed` and `stateful_output` allow a reader
  to verify one reachable transition at a time. `placed` composes
  the pure observation with the existing physical spine producer.
  Its machine costs cover the producer alone.

Build in order with the stem ReleaseSpineLaw and suffixes Suffix, Emit,
Fold, Archive, Tables, Transfer, Readback, Output, Cast, Boundary, Fixture,
Prefix, then this file.
-/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame Follows plan)
open RecPlan (fair)

open LinftySVP.Algorithm (Memory State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SpineRAM (Output readBackwards)
open PickScan (Fraction)
open GramRebase (cache)

variable {p n a d : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {v : ℚ}
  {seed : Fraction} {mem : Memory} {C : LevelReuse.Cache n}

theorem goalSq_pos {f : Frame n} (h : 0 < f.variance) : 0 < goalSq f := by
  have pos := Real.sqrt_pos.mpr (Rat.cast_pos.mpr h : 0 < (f.variance : ℝ))
  rw [goalSq, ← Rat.cast_pos (K := ℝ), Pick.cast_qSq (Real.sq_sqrt
    (Rat.cast_nonneg.mpr h.le)).symm]
  exact pow_pos (Pick.q_pos pos _ _) _

/-- A parent invocation on a returned memory. Every emitted table is
computed at the later record's positive variance, using the preceding
record's squared scale and the same child for the whole reader. The
existential equality is the rank transport for that child. -/
theorem release (hn : 0 < n) (full : LinearIndependent ℚ A.col) (t : Fin p → ℚ)
    (pos : 0 < v) (val : (seed.num : ℚ) / seed.den = v)
    (out : Output a d (gsLengthSq A) v C seed mem) :
    let back := readBackwards n mem
    Agreement A t v 6 back ∧ Agreement A t v (6 + Regime.logarithm n) back ∧
    (joint fair A t 6 back).map (unpack (rank A v)) = archive fair n 6 (n+1) A t v ∧
    (finalTable fair A t 6 back).map (read (rank A v)) = RecPlan.build fair n 6 A t v ∧
    (finalTable fair A t (6 + Regime.logarithm n) back).map (read (rank A v)) =
      RecPlan.build fair n (6 + Regime.logarithm n) A t v ∧
    (edges back).length + 1 = (mem 218).toNat ∧
    ∀ i, i+1 < (mem 218).toNat →
      let f := backFrame n mem (i+1)
      let g := backFrame n mem i
      let B := Projector.image A g.start
      let y := projectOff A g.start t
      let z := Projector.step B g.variance n
      (edges back)[i]? = some (f,g) ∧ Follows f g ∧
      LinearIndependent ℚ B.col ∧ z = g.result ∧ 0 < g.variance ∧
      0 < goalSq f ∧ 0 < g.result.index ∧ g.cols = f.remaining ∧ g.remaining < g.cols ∧
      ∃ e : g.cols - z.cut.val = g.remaining, ∀ b (child : Rows g.remaining),
        recorded fair A t b f g (erase child) =
          RecPlan.emit fair B y g.variance (Pick.qSq f.variance n f.result.index) n b
            (reindex e child) := by
  intro back
  have direct := output out pos val t 6
  have publicLaw := output out pos val t (confidence n)
  refine ⟨direct, publicLaw, direct.recover, direct.typed, publicLaw.typed, (emissions out).1, ?_⟩
  intro i hi f g B y z
  obtain ⟨_, _, _, cf, cg, edge⟩ := adjacent out pos val hi
  have idx := (index_bounds cg hn).1
  refine ⟨physical_edge mem n hi, edge, Projector.image_independent A full g.start,
    step_eq cg, cg.positive, goalSq_pos cf.positive, idx, edge.cols,
    edge.rank_drop.trans_eq edge.cols.symm, child_rank cg, ?_⟩
  exact fun b child => recorded_typed fair cg t b f child

/-- Arbitrary placement of the existing spine text. The output state is
fixed before the host is chosen. The final two equalities interpret the
observer after this same run. They add no instructions to the text. -/
theorem placed {X : GramCore.Data p n} {y : GramCore.Column p} {D : ℤ} {entry : State}
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (lay : SpineRAM.Layout a d n) (pos : 0 < v) (val : (seed.num : ℚ) / seed.den = v)
    (input : WindowStep.Input a 0 (cache D X y) seed entry.mem)
    (ptr : entry.mem 217 = (d : ℤ)) (live : entry.halted = false) :
    let sq := gsLengthSq A
    let c := cache D X y
    let k := SpineRAM.fuel sq v c seed
    let E := SpineRAM.writes d (plan sq v n).length
    ∃ z : State, Output a d sq v c seed z.mem ∧
      (∀ b, Agreement A t v b (readBackwards n z.mem)) ∧
      ∀ P, At P entry.pc (SpineRAM.program entry.pc) → ∀ L, entry.pc+230 ≤ L →
        SpineRAM.Placed a d sq v c seed P entry z L ∧
        Runs (SpineRAM.workspace a d c seed) SpineRAM.text entry.mem
          (SpineRAM.ticks n (SpineRAM.width c seed)) E
          (fun m => Output a d sq v c seed m ∧ ∀ b, Agreement A t v b (readBackwards n m)) ∧
        PrefixIn SpineRAM.text entry.mem k E ∧ SameOutside E entry.mem z.mem ∧
        run P k entry = PMF.pure z ∧ z.pc = entry.pc+230 ∧ z.halted = false ∧
        z.time ≤ entry.time + SpineRAM.timeBound n (WindowStep.inputBits c seed)
          (SpineRAM.address a d n L) ∧
        ∀ b,
          (run P k entry).bind (fun s => joint fair A t b (readBackwards n s.mem)) =
            (archive fair n b (n+1) A t v).map store ∧
          (run P k entry).bind (fun s =>
            (finalTable fair A t b (readBackwards n s.mem)).map (read (rank A v))) =
            RecPlan.build fair n b A t v := by
  intro sq c k E
  obtain ⟨z, out, go⟩ := SpineRAM.placed rep full lay pos val input ptr live
  have law := output out pos val t
  refine ⟨z, out, law, ?_⟩
  intro P code L lim
  have e := go P code L lim
  have h := e.proof
  refine ⟨e, h.runs.mono (Finset.Subset.refl _) le_rfl (fun _ _ o =>
    ⟨o, output o pos val t⟩), h.path.writes, h.path.frame, e.span.run, e.pc, e.awake, e.time, ?_⟩
  intro b
  have exec : run P k entry = PMF.pure z := e.span.run
  rw [exec, PMF.pure_bind, PMF.pure_bind]
  exact ⟨(law b).history, (law b).typed⟩

-- Executable definitions, including the independent typed reference.
#print axioms RecPlan.emit
#print axioms RecPlan.grow
#print axioms RecPlan.build
#print axioms SpineRAM.readBackwards
#print axioms recorded
#print axioms kernel
#print axioms sweep
#print axioms joint
#print axioms finalTable
#print axioms archive
#print axioms logged

-- Main laws and boundary tests.
#print axioms plan_joint
#print axioms plan_typed
#print axioms Agreement.recover
#print axioms Agreement.forest
#print axioms Agreement.table
#print axioms Agreement.stateful
#print axioms output
#print axioms output_prefix
#print axioms prefix_forest
#print axioms stateful_output
#print axioms goalSq_pos
#print axioms release
#print axioms placed
#print axioms zero_first
#print axioms immediate_stop
#print axioms rank_zero
#print axioms empty_history
#print axioms three_physical

end CVPRelease.SpineLaw
