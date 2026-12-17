import ExactCVP.ReleaseEmitCastJoint
import ExactCVP.ReleaseEmitCastMemory

/-! # Boundary and order checks for the cast bridge -/

namespace CVPRelease.EmitCast.Boundary

open CVP.IntegerAveraging (Vec)
open GDD.Prob (iidList)
open RecPlan (fair)
open SpineLaw (Rows depth confidence)
open Front (arrivals cap)

variable {p l : ℕ}

/-- With no child, all routing entropy remains present in the emitted
law. In particular there is no draw of a surrogate terminal table. -/
theorem empty_child (B : Spec.Basis p l) (y : Fin p → ℚ) (v target : ℚ) (n q : ℕ) :
    let j := depth n (Projector.step B v n).index
    let w := Regime.pad n
    let R := Cover.repetitions l w q
    let u := arrivals l 0 w
    let tree := (SplitPaths.routeWords j u).map
      (SplitPaths.collect (ProjectForest.empty l) j (cap l 0 w) (List.replicate u 0))
    (prepared B y v n []).count = 0 ∧ (mark B y v n []).bits = 0 ∧
      (iidList tree R).map (fun ts => finish B y target n ts.flatten) =
        RecPlan.emit fair B y v target n q [] := by
  intro j w R u tree
  refine ⟨(empty B y v n).1, (empty B y v n).2.2, ?_⟩
  have eq : tree = SplitPaths.tree j l w (prepared B y v n []).read :=
    (empty_tree B y v n j w).symm
  rw [eq]
  exact emit_physical B y v target n [] q

/-- At rank zero even a nonempty child with a different tape width
has exactly the same mark and path output law. -/
theorem zero_tree (r : TableReader.Reader 0 0) (j w : ℕ) :
    let u := arrivals 0 0 w
    let M := ProjectForest.empty 0
    SplitPaths.tree j 0 w r.read =
      (SplitPaths.routeWords j u).map
        (SplitPaths.collect M j (cap 0 0 w) (List.replicate u 0)) := by
  intro u M
  have eq : r.read M = Function.const _ (0 : Vec (15*0+0)) := by
    funext b i
    exact Fin.elim0 i
  rw [fresh j w _ M, eq, PMF.map_const, zeros, PMF.pure_bind]

theorem rank_zero (B : Spec.Basis p 0) (y : Fin p → ℚ) (v target : ℚ) (n q : ℕ)
    (child : Rows (0-(Projector.step B v n).cut.val)) :
    (childRows B v n child).length = child.length ∧
    ForestArgs.rowWords (childRows B v n child) = [] ∧
    RecPlan.emit fair B y v target n q child = RecPlan.emit fair B y v target n q [] := by
  refine ⟨child_count B v n child, ?_, ?_⟩
  · rw [child_words]
    apply List.length_eq_zero_iff.mp
    rw [ForestArgs.rowWords_length]
    exact (congrArg (child.length * ·) (Nat.zero_sub _)).trans (Nat.mul_zero _)
  · rw [← emit_physical, ← emit_physical, zero_tree, zero_tree]

/-- A concrete empty output is possible even for a nonempty child, at
every confidence and with the true tape length. -/
theorem all_false (B : Spec.Basis p l) (y : Fin p → ℚ) (v target : ℚ) (n q : ℕ)
    (child : Rows (l-(Projector.step B v n).cut.val)) :
    let j := depth n (Projector.step B v n).index
    let w := Regime.pad n
    let R := Cover.repetitions l w q
    finish B y target n (Front.execute Shear.splitCoeffs Shear.splitIndex j l w R
      (prepared B y v n child).read (fun _ => false)) = [] := by
  intro j w R
  rw [tape B y v target n child j w q]
  exact TableRows.rows_false B y target n _ j w R _

/-- A duplicate straddles the tree boundary. The last occurrence wins
and the tie at scores one survives in chronological order. -/
theorem signed_order :
    let B : Spec.Basis 1 1 := fun _ _ => 1
    let y : Fin 1 → ℚ := fun _ => 0
    let ts : List (Rows (15*0+1)) :=
      [[fun _ => 3, fun _ => -1], [], [fun _ => 1, fun _ => -1, fun _ => 4]]
    ForestArgs.rowWords (lowerRows ts.flatten) = [3,-1,1,-1,4] ∧
      ForestArgs.rowWords (finish B y 0 1 ts.flatten) = [1,-1] := by decide

/-- An empty row has a count even when it has no words. The singleton
is distinct from the fallback input, and both cast without copying. -/
theorem delimiters :
    let xs : Rows (15*0+0) := [fun _ => 0]
    (lowerRows xs).length = 1 ∧ (lowerRows ([] : Rows (15*0+0))).length = 0 ∧
      SpineLaw.erase (lowerRows xs) = [[]] ∧ ForestArgs.rowWords (lowerRows xs) = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

open SpineRAM (front pivot bottom small)
open WindowStep (testA test_lengths)

/-- The signed-seed fixture goes from a zero cut through a strictly
positive residual rank to a full cut. The repetitions change with the
projected rank, while both reader depths use the original rank. -/
theorem schedule :
    front.cut = 0 ∧ pivot.cut = 1 ∧ pivot.remaining = 1 ∧ bottom.remaining = 0 ∧
    depth 2 pivot.result.index = 47 ∧ depth 2 bottom.result.index = 47 ∧
    Cover.repetitions pivot.cols (Regime.pad 2) (confidence 2) = 384 ∧
    Cover.repetitions bottom.cols (Regime.pad 2) (confidence 2) = 352 ∧
    ForestArgs.rowWords (SpineLaw.reindex (frameRank pivot)
      [fun _ => -7, fun _ => 9, fun _ => -7]) = [-7,9,-7] := by decide

/-- Both conditional physical forests on those records, including the
second emission if the first result is an empty list. -/
theorem two_edges (t : Fin 2 → ℚ) :
    let law := SpineLaw.joint fair testA t (confidence 2) [bottom,pivot,front]
    let trees := fun (f g : Spine.Frame 2) (h : SpineLaw.History) =>
      let r := frameReader testA t g (SpineLaw.read g.remaining (SpineLaw.top h))
      let w := Regime.pad 2
      let R := Cover.repetitions g.cols w (confidence 2)
      (iidList (SplitPaths.tree (depth 2 g.result.index) g.cols w r.read) R).map
        (fun ts => SpineLaw.erase (finish (Projector.image testA g.start)
          (RationalChart.projectOff testA g.start t) (SpineLaw.goalSq f) 2 ts.flatten) :: h)
    law = ((trees pivot bottom [SpineLaw.terminal]).bind (trees front pivot)) := by
  intro law trees
  have tr := Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg testA) (by decide : 0 < small)
  rw [test_lengths, SpineRAM.three_plan, ← test_lengths] at tr
  have edge (g f : Spine.Frame 2) (hg : g ∈ [front,pivot,bottom]) (h : SpineLaw.History) :
      trees f g h = (SpineLaw.kernel fair testA t (confidence 2) f g (SpineLaw.top h)).map
        (fun ys => ys :: h) := by
    rw [SpineLaw.kernel, PMF.monad_map_eq_map, PMF.map_comp, ← decoded (tr.context g hg)]
    symm
    exact PMF.map_comp ..
  have first := edge bottom pivot (by simp) [SpineLaw.terminal]
  have next := funext (edge pivot front (by simp))
  unfold law
  rw [first, next, PMF.bind_map, SpineLaw.three_joint]
  rfl

#print axioms empty_child
#print axioms zero_tree
#print axioms rank_zero
#print axioms all_false
#print axioms signed_order
#print axioms delimiters
#print axioms schedule
#print axioms two_edges

end CVPRelease.EmitCast.Boundary
