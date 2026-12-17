import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseProjectForest
import ExactCVP.ReleaseSplitForest
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseAuxReader
import ExactCVP.ReleaseTreeHead
import ExactCVP.ReleaseEmitCastBoundary

/-!
# Projected emission in physical forest coordinates

* `release` displays the basis, residual input, series reader, independent
  tree law, global selection and output cast at the public confidence.
  `emit` and `emit_physical` allow any confidence. `program` proves
  pointwise agreement for every lawful supply of bits using `tape`.
* `erase_eq` identifies the entire dependent reader. `fresh_batch`
  specializes the matrix and keeps independent path words even for a
  zero-bit mark. `request_tree` uses the nonempty LeafBatch interface.
* `at_edge` gives the typed call at two successive frames. `local_emit`
  uses the preceding frame's local projection. `joint_forest` keeps
  the whole conditional history, and `readback` uses the physical
  addresses of two consecutive records.
* `registers`, `offsets`, `ports`, `cursor`, `append`, `bits` and `fits` give
  the layout. `placed` charges the initializer. `physical` observes
  the placed head and one fresh batch for a resident nonempty reader.
  Their downstream independent repetitions and selection are PMF laws.

Build the ReleaseEmitCast suffixes Reader, Tree, Forest, Frames, Batch,
Tape, Layout, Placed, Head, Memory, Joint, Boundary, then this entry.
-/

namespace CVPRelease.EmitCast

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame Context Follows)
open SpineLaw (Rows reindex depth confidence)
open GDD.Prob (iidList)
open RecPlan (fair)

variable {p l n : ℕ}

/-- The public bridge. The cut is recomputed on the wider column type
for the physical reader. Both possible orders of casting and selecting
give the same ordered table. No positivity or support premise is used. -/
theorem release (B : Spec.Basis p l) (y : Fin p → ℚ) (v target : ℚ) (n : ℕ)
    (child : Rows (l-(Projector.step B v n).cut.val)) :
    let e : 15*0+l = l := Nat.zero_add l
    let C : Spec.Basis p (15*0+l) := fun i j => B i (Fin.cast e j)
    let z := Projector.step B v n
    let u := Projector.step C v n
    let h : 15*0+l-u.cut.val = l-z.cut.val := SpineLaw.residual_cast e B v n
    let xs := reindex h child
    let j := 24*Regime.logarithm n*z.index-1
    let w := Regime.pad n
    let R := Cover.repetitions l w (6+Regime.logarithm n)
    let r := SeriesRows.prepare C (Nat.le_of_lt_succ u.cut.isLt) y v n u.index
      (24*Regime.logarithm n*u.index-1+1) xs
    let a := AuxReader.erase p l B z.cut.val (Nat.le_of_lt_succ z.cut.isLt)
      y v n z.index (j+1) child
    let tree := SplitPaths.tree j l w r.read
    let trees := iidList tree R
    let δ := TableRows.margin n target
    let result := RecPlan.emit fair B y v target n (6+Regime.logarithm n) child
    u.index = z.index ∧ u.cut.val = z.cut.val ∧
    xs.length = child.length ∧ ForestArgs.rowWords xs = ForestArgs.rowWords child ∧
    r.count = a.bits ∧
    tree.map (reindex e.symm) = ProjectForest.one j w a.sample ∧
    trees.map (fun ts => reindex e.symm
      (TableRows.select (TableRows.score C y) δ ts.flatten)) = result ∧
    trees.map (fun ts => TableRows.select (TableRows.score B y) δ
      (reindex e.symm ts.flatten)) = result := by
  intro e C z u h xs j w R r a tree trees δ result
  have win := window B v n
  exact ⟨win.1, win.2.1, child_count B v n child, child_words B v n child,
    (count B y v n child).symm, one B y v n child j w,
    public_emit B y v target n child, emit B y v target n child (confidence n)⟩

/-- At an edge the input is typed at the current remaining rank, the
result at the preceding remaining rank. The current record supplies the
reader parameters, the preceding record the squared selection scale. -/
theorem at_edge {A : Spec.Basis p n} {f g : Frame n}
    (ctx : Context (gsLengthSq A) n g) (edge : Follows f g)
    (t : Fin p → ℚ) (child : Rows g.remaining) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let j := 24*Regime.logarithm n*g.result.index-1
    let w := Regime.pad n
    let q := 6+Regime.logarithm n
    let R := Cover.repetitions g.cols w q
    let r := frameReader A t g child
    let target := Pick.qSq f.variance n f.result.index
    let law := (iidList (SplitPaths.tree j g.cols w r.read) R).map
      (fun ts => finish B y target n ts.flatten)
    let typed := reindex (SpineLaw.child_rank ctx) child
    ForestArgs.rowWords typed = ForestArgs.rowWords child ∧
    law = SpineLaw.recorded fair A t q f g (SpineLaw.erase child) ∧
    law = RecPlan.emit fair B y g.variance target n q typed ∧
    law.map (reindex edge.cols.symm) =
      (SpineLaw.recorded fair A t q f g (SpineLaw.erase child)).map (reindex edge.cols.symm) := by
  intro B y j w q R r target law typed
  have eq : law = SpineLaw.recorded fair A t q f g (SpineLaw.erase child) := by
    unfold law r
    rw [frameReader_eq ctx]
    exact recorded ctx t q f child
  exact ⟨SpineLaw.row_words _ _, eq, eq.trans (SpineLaw.recorded_typed fair ctx t q f child),
    congrArg (PMF.map (reindex edge.cols.symm)) eq⟩

-- Executable definitions.
#print axioms widen
#print axioms lower
#print axioms lowerRows
#print axioms castMark
#print axioms childRows
#print axioms prepared
#print axioms mark
#print axioms finish
#print axioms frameReader
#print axioms request
#print axioms liveReader
#print axioms RecPlan.emit
#print axioms Forest.forest
#print axioms SpineLaw.recorded
#print axioms ForestArgs.emitArgs

-- Transport, tree, table and spine laws.
#print axioms residual
#print axioms window
#print axioms depth_eq
#print axioms lowerRows_eq
#print axioms lower_words
#print axioms lower_count
#print axioms lower_erase
#print axioms lower_flatten
#print axioms child_words
#print axioms child_count
#print axioms prepare_eq
#print axioms supply_cast
#print axioms zeros
#print axioms erase_eq
#print axioms count
#print axioms sample
#print axioms one
#print axioms fresh_batch
#print axioms request_tree
#print axioms emit
#print axioms public_emit
#print axioms forest_emit
#print axioms tape
#print axioms program
#print axioms release
#print axioms at_edge
#print axioms adjacent
#print axioms local_emit
#print axioms joint_forest
#print axioms readback

-- Memory interpretations and boundary cases.
#print axioms registers
#print axioms offsets
#print axioms ports
#print axioms bits
#print axioms fits
#print axioms recorded_live
#print axioms placed
#print axioms physical
#print axioms Boundary.empty_child
#print axioms Boundary.rank_zero
#print axioms Boundary.all_false
#print axioms Boundary.signed_order
#print axioms Boundary.delimiters
#print axioms Boundary.schedule
#print axioms Boundary.two_edges

end CVPRelease.EmitCast
