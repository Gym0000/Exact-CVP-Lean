import ExactCVP.ReleaseOrientRelease
import ExactCVP.ReleaseKernelFee
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseTrialFold
import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseLinkRate

/-!
# Reservation for the complete two-order search

The reservation depends on the dimensions, data widths and a list cap.
The incoming cursor and the host program are used only for pricing.
-/

namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost HasRate Fits)
open LinftySVP.Algorithm (Program)
open OrientFork (Request)
open OrientLink (data width)
open DenseFeed (Source Side)
open LinkRate (const_rate scale_rate rank_rate addressBits_rate)
open WalkFinish (sum_size product_size)

variable {m n b s a pc len f : ℕ} {r : Request m n}

/-- Bounds on the original rational encoding and the actual resident lists.
The list cap is numerical. Both lists may contain repeated rows. -/
structure Inputs (r : Request m n) (b s : ℕ) : Prop where
  rows : m ≤ b
  wire : (Spec.cvpBits r.B r.t).length ≤ b
  digits : r.inputBits ≤ b
  left : r.u ≤ s
  right : r.v ≤ s

/-- The extra three bounds for time are on binary lengths only. -/
structure Sizes (r : Request m n) (pc len b s a : ℕ) : Prop extends Inputs r b s where
  site : pc.size ≤ a
  host : len.size ≤ a
  cursor : r.F.size ≤ a

def scale (b s : ℕ) := 2*b + 1 + ShortBits.width s

/-- The two adapters each reserve m words. The 17 words hold the saved
registers and reply descriptors. Both arms have room for a final row. -/
def room (n b s : ℕ) :=
  17 + 2*(b + KernelFee.G n (scale b s)) + Nat.pow 2 n * (n+1) + n

theorem lengths (d : Source m n) (o : Side) (x : d.xs.length ≤ s) (y : d.ys.length ≤ s) :
    (d.gate o).u ≤ s ∧ (d.gate o).v ≤ s := by
  cases o
  · exact ⟨x,y⟩
  · exact ⟨y,x⟩

theorem Inputs.width_le (h : Inputs r b s) : width r ≤ scale b s := by
  have := h.wire
  have := h.digits
  unfold width ScoreRAM.wireWidth scale
  omega

theorem Inputs.extra (h : Inputs r b s) (o : Side) :
    OrderPair.extra (data r) o (width r) ≤ b + KernelFee.G n (scale b s) := by
  obtain ⟨x,y⟩ := lengths (data r) o h.left h.right
  have le : s.size ≤ scale b s := by rw [scale,ShortBits.width_eq]; omega
  apply Nat.add_le_add h.rows
  exact KernelFee.growth_le ⟨h.rows.trans (by unfold scale; omega),h.width_le,
    (Nat.size_le_size x).trans le,(Nat.size_le_size y).trans le⟩

theorem Inputs.cap (h : Inputs r b s) :
    OrderPair.cap (data r) (width r) + n ≤ r.F + room n b s := by
  have := h.extra .forward
  have := h.extra .reverse
  have eq : (data r).F = r.F := rfl
  unfold OrderPair.cap OrderPair.cut OrderFrame.free room
  omega

theorem Inputs.space (h : Inputs r b s) : OrientLink.limit r ≤ r.F + room n b s := by
  refine max_le ?_ h.cap
  have cut : r.cutoff ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have := Nat.mul_le_mul_right n cut
  rw [Request.ceiling,room,Nat.pow_eq,Nat.mul_add (2^n),Nat.mul_one]
  omega

theorem free_cut (r : Request m n) :
    OrderFrame.free (data r).F ≤ OrderPair.cut (data r) (width r) := Nat.le_add_right ..

theorem cut_cap (r : Request m n) :
    OrderPair.cut (data r) (width r) ≤ OrderPair.cap (data r) (width r) := Nat.le_add_right ..

variable {B S X Y : Cost} {e : ℝ} {c : Schedule} {ρ δ : ℝ}

theorem size_add_rate (x : HasRate (fun n L => (X n L).size) 0)
    (y : HasRate (fun n L => (Y n L).size) 0) :
    HasRate (fun n L => (X n L + Y n L).size) 0 := by
  refine ((x.add y).add (const_rate 1)).mono fun n L => (sum_size ..).trans ?_
  omega

theorem size_mul_rate (x : HasRate (fun n L => (X n L).size) 0)
    (y : HasRate (fun n L => (Y n L).size) 0) :
    HasRate (fun n L => (X n L * Y n L).size) 0 :=
  (x.add y).mono fun _ _ => product_size ..

theorem scale_rate_zero (hb : HasRate B 0) (hs : HasRate S e) :
    HasRate (fun n L => scale (B n L) (S n L)) 0 := by
  simp only [scale,ShortBits.width_eq]
  exact ((scale_rate 2 hb).add (const_rate 1)).add (addressBits_rate hs)

theorem room_rate (hb : HasRate B 0) (hs : HasRate S e) :
    HasRate (fun n L => (room n (B n L) (S n L)).size) 0 := by
  have h : HasRate (fun n _ => (2^n : ℕ).size) 0 := by
    simp only [Nat.size_pow]
    exact rank_rate.add (const_rate 1)
  have k := KernelFee.G_size_rate (scale_rate_zero hb hs)
  unfold room
  apply size_add_rate _ (addressBits_rate rank_rate)
  apply size_add_rate _ (size_mul_rate h (addressBits_rate (rank_rate.add (const_rate 1))))
  apply size_add_rate (const_rate (Nat.size 17))
  exact size_mul_rate (const_rate (Nat.size 2)) (size_add_rate (addressBits_rate hb) k)

/-- Uniform increment for the warm list cap, independent even of the
bit length of the initial frontier. -/
def G (c : Schedule) (B : Cost) : Cost := fun n L =>
  room n (B n L) (JoinEnvelope.warmSize c n L)

theorem G_size_rate (fit : Fits c ρ δ) (hb : HasRate B 0) :
    HasRate (fun n L => (G c B n L).size) 0 :=
  room_rate hb (JoinEnvelope.warmSize_rate fit)

#print axioms scale
#print axioms room
#print axioms G
#print axioms lengths
#print axioms Inputs.width_le
#print axioms Inputs.extra
#print axioms Inputs.cap
#print axioms Inputs.space
#print axioms room_rate
#print axioms G_size_rate
end CVPRelease.OrientRate
