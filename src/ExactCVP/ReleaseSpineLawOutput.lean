import ExactCVP.ReleaseSpineLawReadback

/-!
# From a successful spine output to the recursive experiment

`Agreement` packages equalities of laws, with the typed parent result
and the whole joint history. Its frame and edge theorems can be used
directly on decompositions of the list read back from RAM.
-/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame Follows plan)
open RecPlan (fair)

open LinftySVP.Algorithm (Memory)
open SpineRAM (Output readBackwards)
open PickScan (Fraction)
open LevelReuse (Cache)
open GDD.Prob (iidList)

variable {p n b a d : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {v : ℚ}
  {seed : Fraction} {mem : Memory} {C : Cache n}
  {back pre post : List (Frame n)} {f g : Frame n}

structure Agreement (A : Spec.Basis p n) (t : Fin p → ℚ) (v : ℚ) (b : ℕ)
    (back : List (Frame n)) : Prop where
  records : back = (plan (gsLengthSq A) v n).reverse
  trace : Spine.Trace (gsLengthSq A) n back.reverse
  history : joint fair A t b back = (archive fair n b (n+1) A t v).map store
  live : finalTable fair A t b back = (RecPlan.build fair n b A t v).map erase
  typed : (finalTable fair A t b back).map (read (rank A v)) = RecPlan.build fair n b A t v

theorem agreement (A : Spec.Basis p n) (t : Fin p → ℚ) (pos : 0 < v) (b : ℕ) :
    Agreement A t v b (plan (gsLengthSq A) v n).reverse := by
  refine ⟨rfl, ?_, plan_joint fair A t pos b, plan_final A t pos b, plan_typed A t pos b⟩
  rw [List.reverse_reverse]
  exact Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg A) pos

/-- The same statement holds at any cache and record addresses satisfying
the actual output predicate. No normalization of the seed is required. -/
theorem output (out : Output a d (gsLengthSq A) v C seed mem)
    (pos : 0 < v) (val : (seed.num : ℚ) / seed.den = v) (t : Fin p → ℚ) (b : ℕ) :
    Agreement A t v b (readBackwards n mem) := by
  rw [(readback out pos val).2]
  exact agreement A t pos b

namespace Agreement

variable (h : Agreement A t v b back)
include h

theorem shape {hist : History} (mem : hist ∈ (joint fair A t b back).support) :
    hist.length = back.length ∧
      List.Forall₂ (fun f rows => Width f.remaining rows) back.reverse hist ∧
      hist.getLast? = some terminal := by
  rw [← List.reverse_reverse back] at mem
  have shape := joint_shape h.trace mem
  exact ⟨shape.1.length_eq.symm.trans List.length_reverse, shape⟩

theorem table (split : back.reverse = pre ++ f :: post) :
    let B := Projector.image A f.start
    let y := projectOff A f.start t
    let l := f.cols - (Projector.step B f.variance n).cut.val
    (joint fair A t b back).map (fun hist => read l (top (hist.drop pre.length))) =
      RecPlan.build fair n b B y f.variance := by
  have tr := h.trace
  rw [split] at tr
  rw [← List.reverse_reverse back, split]
  exact suffix_build tr t b

/-- The cut can stay zero only at the initial call. This certificate
exposes the inputs for a single auxiliary reader and forest header. -/
theorem edge (split : back.reverse = pre ++ f :: g :: post)
    (full : LinearIndependent ℚ A.col) (hn : 0 < n) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    Follows f g ∧ g.cols = f.remaining ∧ 0 < g.cols ∧ g.remaining < g.cols ∧
    LinearIndependent ℚ B.col ∧ 0 < g.variance ∧
    Projector.step B g.variance n = g.result ∧
    0 < g.result.index ∧ g.result.index ≤ (Regime.logarithm n)^3 ∧
    depth n g.result.index + 1 = 24 * Regime.logarithm n * g.result.index ∧
    (∀ addr, (ForestArgs.emitArgs n g.cols g.result.index addr).Valid) ∧
    kernel fair A t b f g = invoke fair n b g.variance (goalSq f) ⟨g.cols, B, y⟩ := by
  intro B y
  have tr := h.trace
  rw [split] at tr
  have tail := trace_tail tr
  have edge := tail.chain.getElem 0 (by simp)
  change Follows f g at edge
  have cg := tail.context g (by simp)
  obtain ⟨lo, hi, dep⟩ := index_bounds cg hn
  exact ⟨edge, edge.cols, edge.removes.trans_le g.cut_le, edge.rank_drop.trans_eq edge.cols.symm,
    Projector.image_independent A full _, cg.positive, step_eq cg, lo, hi, dep,
    fun _ => ForestArgs.emit_valid hn, kernel_eq fair cg t b f⟩

/-- Given any emitted frame, condition on the whole deeper history. The
mark sampler is defined once from its head and used for all the trees. -/
theorem forest (split : plan (gsLengthSq A) v n = pre ++ f :: g :: post) :
    let μ := joint fair A t b back
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let j := depth n g.result.index
    let w := Regime.pad n
    μ.map (List.drop pre.length) =
      (μ.map (List.drop (pre.length+1))).bind fun h =>
        let r := marks B y g.variance n g.result (top h)
        (iidList (ProjectForest.one j w r.sample) (Cover.repetitions g.cols w b)).map
          (fun trees =>
            erase (TableRows.select (TableRows.score B y)
              (TableRows.margin n (goalSq f)) trees.flatten) :: h) := by
  rw [h.records, split]
  exact joint_forest A t b pre f g post

/-- All parts of the typed witness, including the deeper tables, can be
recovered from the same draw. -/
theorem recover :
    (joint fair A t b back).map (unpack (rank A v)) = archive fair n b (n+1) A t v := by
  rw [h.history, PMF.map_comp]
  erw [unpack_store, PMF.map_id]

/-- The parent consumes the returned table once, with any continuation. -/
theorem use_child {α : Type} (k : Rows (rank A v) → PMF α) :
    (joint fair A t b back).bind (fun hist => k (read (rank A v) (top hist))) =
      (RecPlan.build fair n b A t v).bind k := by
  have eq : (joint fair A t b back).map (read (rank A v) ∘ top) =
      RecPlan.build fair n b A t v :=
    (PMF.map_comp ..).symm.trans ((congrArg (PMF.map (read (rank A v)))
      (top_joint A t b back)).trans h.typed)
  exact (PMF.bind_map (joint fair A t b back) (read (rank A v) ∘ top) k).symm.trans
    (congrArg (fun μ => PMF.bind μ k) eq)

theorem stateful {S : Type} {view : S → Table} {next : Step PMF n S} {init : PMF S}
    (start : init.map view = PMF.pure terminal)
    (step : Matches A t b back.reverse view next init) :
    (logged view next init back).map (observe view) = (archive fair n b (n+1) A t v).map store ∧
    (sweep next init back).map (read (rank A v) ∘ view) = RecPlan.build fair n b A t v := by
  have hist := transfer_joint h.trace start step
  have live := transfer_final h.trace start step
  rw [List.reverse_reverse] at hist live
  exact ⟨hist.trans h.history, (PMF.map_comp ..).symm.trans
    ((congrArg (PMF.map (read (rank A v))) live).trans h.typed)⟩

end Agreement

/-- The public list call adds the logarithm exactly once. Its first
chronological frame consumes the table by running the original forest. -/
theorem list_call {m : ℕ} (B : Spec.Basis p (15*d+m)) (y : Fin p → ℚ) (v : ℚ)
    (back : List (Frame (15*d+m)))
    (h : Agreement B y v (confidence (15*d+m)) back) (a : ℕ) :
    let l := 15*d+m
    ForestInput.raw B y v fair d a 4 =
      (joint fair B y (confidence l) back).bind fun hist =>
        Forest.forest B y v fair l a (ForestInput.count l 4) (read (rank B v) (top hist)) := by
  intro l
  rw [ForestArgs.raw_split, Forest.program]
  exact (h.use_child (Forest.forest B y v fair l a (ForestInput.count l 4))).symm

/-- The literal argument 6 and the incremented argument give distinct
repetition counts at every positive original rank. -/
theorem repetitions_lt (hn : 0 < n) (l : ℕ) :
    Cover.repetitions l (Regime.pad n) 6 <
      Cover.repetitions l (Regime.pad n) (confidence n) := by
  have pos : 0 < Regime.logarithm n := by
    rw [Regime.logarithm_eq]
    exact CVP.Parameters.ell_pos hn
  unfold Cover.repetitions confidence
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by decide) (pow_pos (by decide) _))

#print axioms Agreement
#print axioms agreement
#print axioms output
#print axioms Agreement.shape
#print axioms Agreement.table
#print axioms Agreement.edge
#print axioms Agreement.forest
#print axioms Agreement.recover
#print axioms Agreement.use_child
#print axioms Agreement.stateful
#print axioms list_call
#print axioms repetitions_lt

end CVPRelease.SpineLaw
