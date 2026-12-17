import ExactCVP.ReleaseListRoot
import ExactCVP.ReleaseOriginalCast
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseTreeTailRate
import ExactCVP.ReleaseVacantRate
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope

/-!
# The original forest in cells

The base of the concatenation array follows the two shared tables. Only the
tree reservation and the concatenation slots repeat. All bounds in this file
are independent of the address where the tables are built.
-/

namespace CVPRelease.OrigMeter

open ForestLoop (Batch)
open RootReturn (Data)
open ListSpine (children law variance pick arguments)
open OriginalCast (widen basis child slots perTree extra)
open SpineBudget (rowLimit listVolume)
open TreeTailRate (reserveUnit arenaUnit)

variable {m n b : ℕ} {D : Data m n} {C : children D}

/-- The cut test is the only rank saving used for the child list. -/
def Allowed (D : Data m n) := GridSolve.allowed D.A D.d (variance D) = true

theorem split (ok : Allowed D) : 15*D.d ≤ n := by
  have := (SpineBudget.filter_cut ok).2.1
  omega

theorem supported_length (ok : Allowed D) (mem : C ∈ (law D).support) :
    C.length ≤ rowLimit n D.d :=
  (RecursiveWidth.build_length mem).trans
    (ForestCost.rows_mono _ _ (SpineBudget.filter_cut ok).2.2)

/-- The length is passed to the arithmetic in bits, even if there is no saving. -/
theorem count_bits (mem : C ∈ (law D).support) :
    C.length.size ≤ 8*n + SpineLaw.confidence n + 5 := by
  have h := RecursiveWidth.length_bits (Nat.sub_le ..) (RecursiveWidth.build_length mem)
  rw [ScalarBounds.bits_eq_size] at h
  exact h

theorem slots_le (n d a : ℕ) : slots n d a ≤ listVolume n d a :=
  SpineBudget.slots_le (ForestArgs.listArgs n d a 0 0)

theorem count_le (n d a : ℕ) : ForestInput.count n 4 ≤ listVolume n d a :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem batch_eq (D : Data m n) (hd : 15*D.d ≤ n) (f : ℕ) :
    let x := arguments D f
    let t := Batch.fromArgs x
    t.n = n ∧ t.j = SpineLaw.depth n (pick D).index ∧
    t.count = ForestInput.count n 4 ∧ t.slots = slots n D.d D.a ∧
    (t.k+t.cap+1)*t.count = listVolume n D.d D.a :=
  ⟨widen hd,rfl,rfl,rfl,rfl⟩

/-- The vacant branch still draws a matrix, generates routing bits and peels.
Its per-record suffix fits the same cell polynomial as the nonempty branch. -/
theorem vacant_le {t : Batch} (dim : t.n ≤ b) (level : t.j ≤ b) :
    VacantForest.reserve t ≤ (t.k+t.cap+1)*reserveUnit b := by
  let front := 2*(15*t.d*t.r) + t.n*t.n + t.n
  let record := t.n + TreeEdge.stride t.j + 2 + 2*(t.n+10)
  have rect : 15*t.d*t.r ≤ b*b := Nat.mul_le_mul
    ((Nat.le_add_right ..).trans dim) ((Nat.le_add_left ..).trans dim)
  have head : front ≤ TreeTailRate.headCells b := by
    have sq := Nat.mul_le_mul dim dim
    rw [TreeTailRate.headCells,Nat.pow_eq,pow_two]
    unfold front
    omega
  have eq : VacantForest.reserve t =
      front + (t.k*record + (t.j+1)*t.n + t.cap*(t.n+4)) := by
    rw [VacantForest.reserve,Front.recordBits_eq,zero_add]
    unfold front record TreeEdge.stride
    ring
  have tail : t.k*record + (t.j+1)*t.n + t.cap*(t.n+4) ≤
      (t.k+t.cap+1)*TreeAppend.cellRate t.n t.j := by
    change _ ≤ (t.k+t.cap+1)*(record + (t.j+1)*t.n + (t.n+4))
    rw [Nat.mul_add (t.k+t.cap+1) _ (t.n+4), Nat.mul_add (t.k+t.cap+1) record]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) (Nat.mul_le_mul_right _ (by omega))
  rw [eq,reserveUnit,Nat.mul_add (t.k+t.cap+1) (TreeTailRate.headCells b)]
  exact Nat.add_le_add (head.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    (tail.trans (Nat.mul_le_mul_left _ (TreeTailRate.cellRate_le dim level)))

/-- The exact cast reader for a positive child count. Changing the allocation
base has no effect on its input or its tape. -/
abbrev reader {q : ℚ} (hd : 15*D.d ≤ n) (C : SpineLaw.Rows (SpineLaw.rank D.A q))
    (pos : 0 < (child (widen hd) D.A q C).length) :=
  FreshForest.reader (OriginalCast.args D.A q D.d D.a 0) (basis (widen hd) D.A) D.t q
    (child (widen hd) D.A q C) pos

def Tape (hd : 15*D.d ≤ n) (C : children D) (b : ℕ) : Prop :=
  ∀ pos, (reader hd C pos).reader.count ≤ b

theorem perTree_le (hd : 15*D.d ≤ n) (dim : n ≤ b)
    (level : SpineLaw.depth n (pick D).index ≤ b) (tape : Tape hd C b) :
    perTree hd D.A D.t (variance D) D.a C ≤
      SpineBudget.items (arguments D 0) * reserveUnit b := by
  let t := Batch.fromArgs (arguments D 0)
  have rank : t.n ≤ b := (widen hd).trans_le dim
  change ForestSwitch.step (arguments D 0) _ _ _ _ ≤ (t.k+t.cap+1)*reserveUnit b
  unfold ForestSwitch.step
  dsimp only
  split
  · rename_i pos
    exact TreeTailRate.reserve_le (t := t) (q := reader hd C pos) ⟨rank,level,tape pos⟩
  · exact vacant_le (t := t) rank level

/-- Both summands pay for actual cells, including the full raw output array. -/
theorem forest_le (hd : 15*D.d ≤ n) (dim : n ≤ b)
    (level : SpineLaw.depth n (pick D).index ≤ b) (tape : Tape hd C b) :
    slots n D.d D.a * n + ForestInput.count n 4 * perTree hd D.A D.t (variance D) D.a C ≤
      listVolume n D.d D.a * arenaUnit b := by
  rw [arenaUnit,Nat.mul_add]
  refine Nat.add_le_add (Nat.mul_le_mul (slots_le ..) dim) ?_
  apply (Nat.mul_le_mul_left (ForestInput.count n 4) (perTree_le hd dim level tape)).trans
  rw [← Nat.mul_assoc, Nat.mul_comm (ForestInput.count n 4)]
  exact le_rfl

theorem shared_le (hm : m ≤ b) (hn : n ≤ b) (C : children D) :
    OriginalCast.shared m n (pick D).cut.val C.length ≤ (C.length+1)*arenaUnit b := by
  have cutBound : (pick D).cut.val ≤ n := Nat.le_of_lt_succ (pick D).cut.isLt
  refine (LayerPrice.increment_le hm hn (cutBound.trans hn)).trans
    ((LayerPrice.reserve_le ..).trans (Nat.mul_le_mul_left _ ?_))
  rw [TreeTailRate.arenaUnit_eq, LayerPrice.S, LayerPrice.fixed]
  nlinarith

/-- A quadratic in the dimension, level and tape bound. -/
def reserve (n d a b : ℕ) := (rowLimit n d + listVolume n d a + 1)*arenaUnit b

theorem reserve_eq (n d a b : ℕ) :
    reserve n d a b = (rowLimit n d + listVolume n d a + 1)*(8*(b*b) + 16*b + 29) := by
  rw [reserve, TreeTailRate.arenaUnit_eq]

theorem extra_le (hd : 15*D.d ≤ n) (ok : Allowed D) (mem : C ∈ (law D).support)
    (hm : m ≤ b) (hn : n ≤ b) (level : SpineLaw.depth n (pick D).index ≤ b)
    (tape : Tape hd C b) : extra hd D.A D.t (variance D) D.a C ≤ reserve n D.d D.a b := by
  rw [extra, Nat.add_assoc]
  apply (Nat.add_le_add (shared_le hm hn C) (forest_le hd hn level tape)).trans
  rw [← Nat.add_mul, reserve]
  exact Nat.mul_le_mul_right _ (by have := supported_length ok mem; omega)

#print axioms reader
#print axioms reserve
#print axioms split
#print axioms supported_length
#print axioms count_bits
#print axioms slots_le
#print axioms count_le
#print axioms batch_eq
#print axioms vacant_le
#print axioms perTree_le
#print axioms forest_le
#print axioms shared_le
#print axioms reserve_eq
#print axioms extra_le

end CVPRelease.OrigMeter
