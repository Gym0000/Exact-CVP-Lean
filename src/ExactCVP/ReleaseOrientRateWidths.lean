import ExactCVP.ReleaseOrientRateSpace

/-! # Binary widths at the actual relocated sites and both possible cursors -/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost HasRate)
open LinftySVP.Algorithm (Program)
open OrientFork (Request)
open OrientLink (data width limit slot)
open DenseFeed (Side Source)
open OrderPair (atFree cap cut)
open OrientSwitch (densePC exitPC)
open LinkRate (const_rate rank_rate)

variable {m n b s a pc len f w : ℕ} {r : Request m n} {Z : Program}

/-- Clock width, computed only after reserving space. The absolute exit
label is bounded even if there is no placement assumption. -/
def clockWidth (c : Schedule) (Z : Program) (n b s a : ℕ) :=
  n + scale b s + a + ShortBits.width (room n b s) +
    ShortBits.width c.q + ShortBits.width c.h + ShortBits.width (7047+32*Z.length) + 12

theorem clockWidth_rate {B S A : Cost} {e : ℝ} (c : Schedule) (Z : Program)
    (hb : HasRate B 0) (hs : HasRate S e) (ha : HasRate A 0) :
    HasRate (fun n L => clockWidth c Z n (B n L) (S n L) (A n L)) 0 := by
  simp only [clockWidth,ShortBits.width_eq]
  have h := ((rank_rate.add (scale_rate_zero hb hs)).add ha).add (room_rate hb hs)
  exact (((h.add (const_rate c.q.size)).add (const_rate c.h.size)).add
    (const_rate (Nat.size (7047+32*Z.length)))).add (const_rate 12)

theorem exit_eq (Z : Program) (pc : ℕ) :
    exitPC (slot Z) pc = pc + (7047+32*Z.length) := by
  rw [OrientSwitch.exit_eq,← OrientLink.program,OrientLink.length]

/-- These inequalities suffice for both arms. In particular the side
prices are never evaluated under an input or layout precondition. -/
structure Widths (r : Request m n) (Z : Program) (pc len s w : ℕ) : Prop where
  rows : m ≤ w
  rank : n ≤ w
  wire : (Spec.cvpBits r.B r.t).length ≤ w
  digits : r.inputBits ≤ w
  words : width r ≤ w
  left : r.u ≤ s
  right : r.v ≤ s
  lists : s.size ≤ w
  q : r.c.q.size ≤ w
  h : r.c.h.size ≤ w
  quota : (Meter.limit r.c n).size ≤ w
  host : len.size ≤ w
  label : (exitPC (slot Z) pc).size ≤ w
  address : (limit r).size ≤ w

theorem Sizes.widths (d : Sizes r pc len b s a) (Z : Program) :
    Widths r Z pc len s (clockWidth r.c Z n b s a) := by
  have rows := d.rows
  have wire := d.wire
  have digits := d.digits
  have host := d.host
  have words := d.toInputs.width_le
  have quota := JoinEnvelope.limit_bits r.c n
  have label := (congrArg Nat.size (exit_eq Z pc)).le.trans (WalkFinish.sum_size ..)
  have address := (Nat.size_le_size d.toInputs.space).trans (WalkFinish.sum_size ..)
  have := d.site
  have := d.cursor
  have sc : scale b s = 2*b + 1 + s.size := by rw [scale,ShortBits.width_eq]
  simp only [clockWidth,ShortBits.width_eq]
  refine ⟨?_,?_,?_,?_,?_,d.left,d.right,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem cap_limit (r : Request m n) : cap (data r) (width r) ≤ limit r :=
  (Nat.le_add_right ..).trans (le_max_right ..)

theorem free_limit (r : Request m n) : OrderFrame.free (data r).F ≤ limit r :=
  (free_cut r).trans ((cut_cap r).trans (cap_limit r))

namespace Widths

variable (d : Widths r Z pc len s w)
include d

theorem addr {i : ℕ} (le : i ≤ limit r) : i.size ≤ w :=
  (Nat.size_le_size le).trans d.address

theorem original : r.F.size ≤ w :=
  d.addr ((Nat.le_add_right r.F 17).trans (free_limit r))

theorem source (le : f ≤ limit r) : (atFree (data r) f).width ≤ 8*w := by
  change m.size + n.size + r.c.q.size + r.c.h.size + r.u.size + r.v.size +
    f.size + (Meter.limit r.c n).size ≤ _
  have := (KernelFee.size_self m).trans d.rows
  have := (KernelFee.size_self n).trans d.rank
  have := d.q
  have := d.h
  have := (Nat.size_le_size d.left).trans d.lists
  have := (Nat.size_le_size d.right).trans d.lists
  have := d.addr le
  have := d.quota
  omega

theorem saved : (data r).width ≤ 8*w :=
  d.source ((Nat.le_add_right r.F 17).trans (free_limit r))

theorem sparse :
    r.widths r.inputBits (exitPC (slot Z) pc) ≤ 8*w := by
  have := d.wire
  have := d.digits
  have := d.q
  have := d.h
  have := (Nat.size_le_size d.left).trans d.lists
  have := (Nat.size_le_size d.right).trans d.lists
  have := d.original
  have := d.label
  unfold Request.widths
  omega

theorem kernel (o : Side) (le : f ≤ cut (data r) (width r)) {j : ℕ}
    (loc : j+66 ≤ exitPC (slot Z) pc) :
    KernelFee.Sizes ((atFree (data r) f).gate o) (width r) (j+66) len w := by
  obtain ⟨x,y⟩ := lengths (atFree (data r) f) o d.left d.right
  have shift : f+m ≤ cap (data r) (width r) :=
    Nat.add_le_add le (Nat.le_add_right ..)
  exact ⟨⟨d.rows,d.words,(Nat.size_le_size x).trans d.lists,(Nat.size_le_size y).trans d.lists⟩,
    d.rank,d.addr (shift.trans (cap_limit r)),(Nat.size_le_size loc).trans d.label,d.host⟩

end Widths

theorem sites (pc : ℕ) (Z : Program) :
    OrderPair.left (densePC pc) + 66 ≤ exitPC (slot Z) pc ∧
    OrderPair.right (densePC pc) Z + 66 ≤ exitPC (slot Z) pc := by
  rw [exit_eq,OrderPair.right,OrderPair.middle,OrderSide.next,OrderPair.left,densePC]
  omega

#print axioms clockWidth
#print axioms clockWidth_rate
#print axioms exit_eq
#print axioms Sizes.widths
#print axioms Widths.source
#print axioms Widths.saved
#print axioms Widths.sparse
#print axioms Widths.kernel
#print axioms sites
end CVPRelease.OrientRate
