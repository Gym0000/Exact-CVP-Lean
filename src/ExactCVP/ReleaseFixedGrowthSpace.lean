import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseAuxScalar
import ExactCVP.ReleaseAuxRate
import ExactCVP.ReleaseReaderPrice
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseTreeTailRate
import ExactCVP.ReleaseVacantRate
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseRisePrice
import ExactCVP.ReleaseLinkRate

/-!
# Storage for the two branches of a single auxiliary forest

The head is paid once per tree. The tape enters additively, and the
routing records use the actual depth of the batch. In particular the
empty branch still reserves space for routing and peeling.
-/

namespace CVPRelease.FixedGrowth

open CVP.Parameters (Cost HasRate constant_one)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open ForestLoop (Batch)
open SpineBudget (levelLimit markLimit rowLimit)
open AuxEntry (Job Valid plan)
open AuxSeal (args child step last)

/-- A uniform cell allowance per arrival, output slot or fixed tree overhead. -/
def treeUnit : Cost := fun n L =>
  TreeTailRate.headCells n + markLimit n L + TreeTailRate.cells (n + levelLimit n)

theorem treeUnit_rate : HasRate treeUnit 0 := by
  have head : HasRate (fun n _ => TreeTailRate.headCells n) 0 :=
    (scale_rate 5 (TreeTailRate.pow_rate rank_rate 2)).add (scale_rate 5 rank_rate)
  exact (head.add SpineBudget.markLimit_rate).add
    (TreeTailRate.cells_rate (rank_rate.add SpineBudget.levelLimit_rate))

/-- Charge the frame save, cache, weighted chart, reverse chart and selector,
then at most three tree items per row of the emitted forest. -/
def U : Cost := fun n L =>
  9 + LayerCache.maxIncrement L n + LayerPrice.S (n+L) + AuxRate.Extra n + 3 * treeUnit n L

theorem U_rate : HasRate U 0 := by
  have cache : HasRate (fun n L => LayerCache.maxIncrement L n) 0 :=
    (scale_rate 3 (mul_zero_rate (rank_rate.add constant_one) length_rate)).add
      (((mul_zero_rate rank_rate rank_rate).add (scale_rate 3 rank_rate)).add constant_one)
  exact ((((const_rate 9).add cache).add (LayerPrice.S_rate (rank_rate.add length_rate))).add
    (AuxRate.Extra_rate rank_rate)).add (scale_rate 3 treeUnit_rate)

variable {n L m c : ℕ} {t : Batch}

/-- Split the exact empty-tree reservation at the end of the matrix.
The remaining record lengths are the same summands as in the tree tail. -/
theorem vacant_split (t : Batch) :
    VacantForest.reserve t =
      2*(15*t.d*t.r) + t.n*t.n + t.n +
        (t.k*(t.n + TreeEdge.stride t.j + 2 + 2*(t.n+10)) +
          (t.j+1)*t.n + t.cap*(t.n+4)) := by
  rw [VacantForest.reserve, Front.recordBits_eq, zero_add, TreeEdge.stride]
  ring

theorem vacant_tail (t : Batch) :
    VacantForest.reserve t ≤ 2*(15*t.d*t.r) + t.n*t.n + t.n +
      (t.k+t.cap+1)*TreeAppend.cellRate t.n t.j := by
  rw [vacant_split, TreeAppend.cellRate, Nat.mul_add (t.k+t.cap+1),
    Nat.mul_add (t.k+t.cap+1) _ ((t.j+1)*t.n)]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    (Nat.mul_le_mul_right _ (by omega))) _

theorem matrix_le (dim : t.n ≤ n) : 2*(15*t.d*t.r) + t.n*t.n + t.n ≤ 3*(n*n) + n := by
  have hd : 15*t.d ≤ n := (Nat.le_add_right ..).trans dim
  have hr : t.r ≤ n := (Nat.le_add_left ..).trans dim
  have := Nat.mul_le_mul hd hr
  have := Nat.mul_le_mul dim dim
  omega

theorem tree_le {a : ℕ} (dim : t.n ≤ n) (depth : t.j ≤ levelLimit n)
    (head : a ≤ TreeTailRate.headCells n + markLimit n L) :
    a + (t.k+t.cap+1)*TreeAppend.cellRate t.n t.j ≤ (t.k+t.cap+1)*treeUnit n L := by
  rw [treeUnit, Nat.mul_add]
  exact Nat.add_le_add (head.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    (Nat.mul_le_mul_left _ (TreeTailRate.cellRate_le (dim.trans (Nat.le_add_right ..))
      (depth.trans (Nat.le_add_left ..))))

/-- This bound does not use a width for the base of the batch. -/
theorem vacant_le (dim : t.n ≤ n) (depth : t.j ≤ levelLimit n) (L : ℕ) :
    VacantForest.reserve t ≤ (t.k+t.cap+1)*treeUnit n L := by
  apply (vacant_tail t).trans
  apply tree_le dim depth
  apply (matrix_le dim).trans
  rw [TreeTailRate.headCells, Nat.pow_eq, sq]
  omega

/-- Use only the cut carried by the reader, the two dimensions and the
number of tape cells. In particular the tape is not squared. -/
theorem fresh_le {q : EndLeaf.Request t.d t.r m c}
    (dim : t.n ≤ n) (depth : t.j ≤ levelLimit n) (tape : q.reader.count ≤ markLimit n L) :
    FreshForest.reserve t q ≤ (t.k+t.cap+1)*treeUnit n L := by
  apply tree_le dim depth
  have cut := q.hk.trans dim
  calc
    _ ≤ 3*(n*n) + n + n*(2+2*n) + markLimit n L + n :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (matrix_le dim)
        (Nat.mul_le_mul cut (by gcongr))) tape) dim
    _ ≤ TreeTailRate.headCells n + markLimit n L := by
      rw [TreeTailRate.headCells, Nat.pow_eq]
      linarith only [Nat.zero_le n]

variable {j : Job m n}

/-- Exact affine identity at the end of the layer tables. The row count
is the length of the concrete reindexed input to the weight frame. -/
theorem plan_eq (ok : Valid j) :
    (plan ok).next = j.free + LayerCache.increment m n j.cur.start +
      LayerPrice.increment m j.rank j.cur.cut j.rows.length := by
  rw [plan, LayerPrice.next_eq]
  change LayerCache.next j.free m n j.cur.start + _ = _
  rw [LayerCache.affine]
  rfl

theorem rank_le (j : Job m n) : j.rank ≤ n :=
  j.rank_eq.symm.trans_le (Nat.sub_le ..)

/-- The two arrays of input dimensions are charged using their shapes.
No bound on the magnitude of a stored cell is needed. -/
theorem plan_le (ok : Valid j) (ambient : m ≤ L) :
    (plan ok).next ≤ j.free + LayerCache.maxIncrement L n +
      (j.rows.length+1)*LayerPrice.S (n+L) := by
  have cache : LayerCache.maxIncrement m n ≤ LayerCache.maxIncrement L n := by
    unfold LayerCache.maxIncrement
    gcongr
  have dim : j.rank ≤ n+L := (rank_le j).trans (Nat.le_add_right ..)
  have layer := LayerPrice.increment_le (N := j.rows.length)
    (ambient.trans (Nat.le_add_left L n)) dim (j.cut_le.trans dim)
  rw [plan_eq]
  exact Nat.add_le_add (Nat.add_le_add_left ((LayerCache.increment_le ..).trans cache) _)
    (layer.trans (LayerPrice.reserve_le ..))

/-- Full allocation after the old job frontier, before any estimates. -/
theorem last_eq (ok : Valid j) :
    last ok = j.free + LayerCache.increment m n j.cur.start +
      LayerPrice.increment m j.rank j.cur.cut j.rows.length +
      (AuxRows.increment j.rank j.cur.cut + 8 + (args ok).slots*(3*j.rank+3) +
        (args ok).reps*step ok) := by
  change AuxRows.next j.rank j.cur.cut (plan ok).next + 8 +
    AuxFinish.growth (Batch.fromArgs (args ok)) (step ok) = _
  rw [AuxRows.next_eq, AuxRate.growth_eq, plan_eq]
  change _ + _ + ((args ok).slots*(3*j.rank+3) + (args ok).reps*step ok) = _
  simp only [Nat.add_assoc]

#print axioms treeUnit
#print axioms U
#print axioms U_rate
#print axioms vacant_le
#print axioms fresh_le
#print axioms plan_eq
#print axioms plan_le
#print axioms last_eq

end CVPRelease.FixedGrowth
