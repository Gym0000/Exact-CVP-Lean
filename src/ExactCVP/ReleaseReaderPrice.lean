import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseEmitCast
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseRecursiveWidth
import ExactCVP.ReleaseReaderPriceZeroCut

/-!
# One original-wire bound for every fresh forest reader

* `price_rate` proves rate zero for the explicit function `price`.
  `readers` bounds the sum of the actual size and the actual bit count.
  `release` specializes the result to the schedule of the public grid.
* `raw` accepts signed integer intervals. `signed_interval` exposes the
  computed fields of a projected reader and the rank-sensitive word bound.
  `original` and `original_physical` cover both types of the original child.
* `marginal`, `auxiliary_law` and `original_law` preserve the probabilities
  of the joint experiment. `cold_history` and `warm_histories` price every
  reader of a supported history. Use `OnHistory.original_reader` and
  `OnHistory.auxiliary_reader` for individual occurrences.
* `direct_iff`, `atTag_iff` and `Trial.readback` recover the witnesses at
  the public calls and on the physical frame list. `Priced.reposition`
  allows the actual frontier selected by the layer handoff.

Build ReleaseReaderPrice with suffixes Scalar, Prefix, Cast, Readers,
History, Grid, Use, Boundary, ZeroCut, then this file.
-/

namespace CVPRelease.ReaderPrice

open Spec (Basis cvpBits)
open Spine (Frame)
open SpineLaw (Table confidence finalTable erase depth)
open SpineBudget (basis Original increment)
open Greedy (Tapes)
open RecPlan (fair)
open CVP.Parameters (Schedule HasRate cold hot labels table)
open ActualTags (queries tolerance)
open ScalarBounds (bits ratBits)
open ForestArgs (emitArgs)
open InputBounds (W)

variable {p n d L : ℕ} {A B : Basis p n} {t : Fin p → ℚ} {Q : ℚ}
    {g : Frame n} {z : Table}

/-- Raw projected call at a signed interval. The estimate uses the
stored frame's input variance, the computed window after widening,
and the signed width of precisely the reindexed child. -/
theorem signed_interval (s : SignedInterval A t L g z) (addr : ℕ) :
    let x := emitArgs n g.cols g.result.index addr
    let j := auxJob A t g addr
    let C := auxRows A g z
    j.basis = EmitCast.widen (Projector.image A g.start) ∧
    j.target = RationalChart.projectOff A g.start t ∧ j.Q = g.variance ∧
    erase C = z ∧ C.length = z.length ∧
    ∀ ne : 0 < C.length,
      let q := FreshForest.reader x j.basis j.target j.Q C ne
      q.i = g.result.index ∧ q.J = depth n g.result.index + 1 ∧
      LevelBits.inputWidth q.A q.t = LevelBits.inputWidth (Projector.image A g.start)
        (RationalChart.projectOff A g.start t) ∧
      LevelBits.inputWidth q.A q.t ≤ W L ∧ ratBits q.Q ≤ W L ∧
      ratBits q.base.variance ≤ W L ∧ bits q.xs.length ≤ 8*n + confidence n + 5 ∧
      EndLeaf.childWidth q.base ≤ g.remaining * increment n L ∧
      HeadRate.readerSize q + q.reader.count ≤ price n L := by
  intro x j C
  have rows := aux_rows s
  refine ⟨rfl,rfl,rfl,rows.2.1,rows.2.2.1,?_⟩
  intro ne q
  have pay := auxiliary_raw s addr
  have scalar := pay.estimate ne
  have idx : q.i = g.result.index := pay.index.symm
  have word : SpineBudget.Signed (g.remaining * increment n L) (erase q.xs) :=
    (congrArg (SpineBudget.Signed _) rows.2.1).mpr s.signed
  refine ⟨idx,congrArg (fun i => depth n i + 1) idx,
    input_cast (EmitCast.rank g.cols) (Projector.image A g.start) _,
    scalar.input,scalar.variance,scalar.rescaled,scalar.counter,?_,scalar.total⟩
  apply HeadRate.child_iff.mpr
  intro i k
  have signed := word.read (15*x.d+x.tail-(Projector.step j.basis j.Q x.n).cut.val)
  erw [SpineLaw.read_erase] at signed
  exact (signed _ (List.get_mem _ i)).size k

/-- Original-wire result for arbitrary rank split and table exponent.
Use the actual cold or hot split to specialize it. The first scale of
a shifted pair may be chosen independently of the filtered variance. -/
theorem readers (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (mem : Q ∈ GridSolve.positions (basis B x) d) (a : ℕ) :
    let A := (Greedy.replay B x n).basis
    let L := (cvpBits B t).length
    let fs := frames A Q
    let e : 15*d+(n-15*d) = n := SpineBudget.split_of_allowed (List.mem_filter.mp mem).2
    let covered := fun y margin =>
      Original A y Q margin d a L fs.reverse ∧
      (∀ C ∈ (RecPlan.build fair n (confidence n) A y Q).support, ∀ addr : ℕ,
        let arg := SpineBudget.original A Q d a addr
        let D : Basis p (15*d+(n-15*d)) := fun r k => A r (Fin.cast e k)
        let xs := rootRows A Q e C
        ∀ ne : 0 < xs.length,
          let q := FreshForest.reader arg D y Q xs ne
          HeadRate.readerSize q + q.reader.count ≤ price n L) ∧
      ∀ (i : ℕ) (g : Frame n), fs[i]? = some g →
        ∀ z ∈ (finalTable fair A y (confidence n) (fs.drop i).reverse).support, ∀ addr : ℕ,
          let arg := emitArgs n g.cols g.result.index addr
          let D := EmitCast.widen (Projector.image A g.start)
          let target := RationalChart.projectOff A g.start y
          let xs := auxRows A g z
          ∀ ne : 0 < xs.length,
            let q := FreshForest.reader arg D target g.variance xs ne
            HeadRate.readerSize q + q.reader.count ≤ price n L
    covered t RationalChart.Exact.zero ∧
    ∀ (c : Schedule) (w : Fin n → Bool), ∀ u ∈ GridSolve.widths A,
      covered (queries A t w).1 (tolerance c n u) ∧
      covered (queries A t w).2 (tolerance c n u) := by
  intro A L fs e covered
  have one {y : Fin p → ℚ} {margin : ℚ}
      (cert : Original A y Q margin d a L fs.reverse) : covered y margin := by
    refine ⟨cert,?_,?_⟩
    · intro C hC addr
      exact (original cert e hC addr).1.total
    · intro i f frame old hold addr
      exact (auxiliary cert ⟨frame,hold⟩ addr).1.total
  obtain ⟨direct,warm⟩ := SpineBudget.replay_filtered full t x mem a
  refine ⟨one direct,?_⟩
  intro c w u hu
  obtain ⟨left,right⟩ := warm c w u hu
  exact ⟨one left,one right⟩

/-- The scheduled theorem has no large-rank, reduction, success or
scale-order premise. Each trial includes every supported prefix and
the original child, even on histories with no surviving roots. -/
theorem release :
    HasRate price 0 ∧
    ∀ (c : Schedule) (p n : ℕ) (B : Basis p n) (t : Fin p → ℚ) (x : Tapes n),
      LinearIndependent ℚ B.col →
      let A := (Greedy.replay B x n).basis
      let L := (cvpBits B t).length
      ∀ u ∈ GridSolve.positions A (cold c n),
        Trial A t u RationalChart.Exact.zero (cold c n) (n-labels c n) L ∧
        ∀ v ∈ GridSolve.positions A (hot c n), ∀ w : Fin n → Bool,
          Trial A (queries A t w).1 v (tolerance c n u) (hot c n) (table n) L ∧
          Trial A (queries A t w).2 v (tolerance c n u) (hot c n) (table n) L := by
  refine ⟨price_rate,?_⟩
  intro c p n B t x full A L u hu
  exact ⟨cold_trial full t x hu,
    fun _ hv w => warm_trials full t x (List.mem_filter.mp hu).1 hv w⟩

-- Executable data and the measured reader.
#print axioms price
#print axioms transport
#print axioms castRows
#print axioms frames
#print axioms auxJob
#print axioms auxRows
#print axioms rootJob
#print axioms rootRows
#print axioms FreshForest.reader
#print axioms HeadRate.readerSize
#print axioms EndLeaf.Request.reader

-- Specifications and main conclusions.
#print axioms InRange
#print axioms Estimate
#print axioms Interval
#print axioms SignedInterval
#print axioms Priced
#print axioms OnHistory
#print axioms Trial
#print axioms Returned
#print axioms Estimate.size
#print axioms Estimate.count
#print axioms Estimate.both
#print axioms price_rate
#print axioms signed_interval
#print axioms readers
#print axioms release

end CVPRelease.ReaderPrice
