import ExactCVP.ReleaseHeaderFeeRate

/-!
# Choosing a header budget before sampling a hot query

The layout calculation uses only the original wire pointer, the start of
setup and the new frontier. The scalar calculation also accounts for the
actual denominator of each of the two shifted queries.
-/

namespace CVPRelease.HeaderFee

open ListHeaders (Side Call)
open LinftySVP.Algorithm (bits)
open CVPBase.Distance (denominator denominator_size)
open WarmClear (afterSide scaleAt gramBase scoreBase)
open CVP.Parameters (Cost HasRate constant_one)
open LinkRate (const_rate mul_zero_rate)

variable {W m n b p f pc : ℕ} {c : Call} {A : Spec.Basis m n}
    {t : Fin m → ℚ} {w : TapeRAM.Tape n}

/-- Both sets of descriptors lie below the new frontier. This is a layout
identity and needs no memory, tape law or setup execution. -/
theorem hot_below (side : Side) (wire : p ≤ f) (room : HotSetup.finish f m n ≤ c.F) :
    Below (side.args p f m n c) (side.view f A t w) := by
  obtain ⟨start, sep, top⟩ := side.bounds f m n
  have moves : CanonRows.nextFree p m n ≤ c.F := by
    rw [HotSetup.finish_eq] at room
    rw [CanonRows.next_eq, CanonRows.extra]
    omega
  unfold afterSide scaleAt gramBase scoreBase at sep
  constructor <;>
    simp only [Side.args, Side.view, ListHeaders.shifted, gramBase, scoreBase] <;> omega

/-- Use the scale of the chosen side even when it differs from the
denominator of the original target. No bounds on the other side are needed. -/
theorem hot_price_le (side : Side) (wire : p ≤ f) (room : HotSetup.finish f m n ≤ c.F)
    (hm : m ≤ W) (hn : n ≤ W) (hf : c.F.size ≤ W) (hp : pc.size ≤ W)
    (hk : c.K.size ≤ W) (hs : c.split.size ≤ W) (ha : c.a.size ≤ W)
    (hx : c.x.size ≤ W) (hy : c.y.size ≤ W) (hb : bits c.b ≤ W) (hq : bits c.q ≤ W)
    (hd : (denominator A (side.query A t w)).size ≤ W) :
    ListHeaders.price side.variant m n (side.args p f m n c) (side.view f A t w) pc ≤ Head W :=
  price_le_of_frontier side.variant (hot_below side wire room) hm hn hf hp
    ⟨hk, hs, ha, hx, hy, hb, hq, hd⟩

/-- A common scale bound for all tapes from the unshifted rational fields.
The leading one covers the empty product when there are no rows. -/
theorem hot_denominator_le (side : Side) (fields : WarmTargets.Widths b A t)
    (w : TapeRAM.Tape n) :
    (denominator A (side.query A t w)).size ≤
      1 + m * (WarmTargets.width n b + (1 + n * b)) := by
  have row (i : Fin m) : (side.query A t w i).den.size ≤ WarmTargets.width n b := by
    obtain ⟨left, right⟩ := InputBounds.warm_rows fields w i
    cases side with
    | left => exact left.size.2
    | right => exact right.size.2.trans (by unfold WarmTargets.width; omega)
  have matrix (i : Fin m) : ∑ j, (A i j).den.size ≤ n * b := by
    calc
      _ ≤ ∑ _j : Fin n, b := Finset.sum_le_sum fun j _ => (fields.matrix i j).2
      _ = n * b := by simp
  refine (denominator_size A (side.query A t w)).trans (Nat.add_le_add_left ?_ 1)
  calc
    _ ≤ ∑ _i : Fin m, (WarmTargets.width n b + (1 + n * b)) :=
      Finset.sum_le_sum fun i _ => Nat.add_le_add (row i) (Nat.add_le_add_left (matrix i) 1)
    _ = _ := by simp

/-- The tape-independent denominator allowance can itself be included in
a rate-zero width, even if the input fields have different size indices. -/
theorem hot_denominator_rate {M R T : Cost} (hm : HasRate M 0) (hr : HasRate R 0)
    (ht : HasRate T 0) :
    HasRate (fun N L => 1 + M N L *
      (WarmTargets.width (R N L) (T N L) + (1 + R N L * T N L))) 0 := by
  simp only [WarmTargets.width_eq]
  have width := (mul_zero_rate (hr.add constant_one) (ht.add (const_rate 2))).add constant_one
  exact constant_one.add (mul_zero_rate hm (width.add (constant_one.add (mul_zero_rate hr ht))))

#print axioms hot_below
#print axioms hot_price_le
#print axioms hot_denominator_le
#print axioms hot_denominator_rate

end CVPRelease.HeaderFee
