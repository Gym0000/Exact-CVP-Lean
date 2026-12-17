import ExactCVP.ReleaseVacantRun
import ExactCVP.ReleaseEmptyTree
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope

/-!
# Widths of the reservation and of the complete range of the forest loop

All estimates here are total on the eight input words. In particular we use
the actual rank of the batch even when the split would fail the input check.
-/

namespace CVPRelease.VacantRate
open ForestArgs (Args)
open ForestLoop (Batch)
open VacantForest (reserve)
open ScalarBounds (size_add size_mul)
open CVP.Parameters (Cost HasRate)
open LinkRate (scale_rate const_rate)

/-- The first seven fields determine the sizes. Both modes are allowed. -/
structure Bounds (x : Args) (b : ℕ) : Prop where
  rank : x.n ≤ b
  current : x.l ≤ b
  split : x.d ≤ b
  exponent : x.a ≤ b
  index : x.i ≤ b
  confidence : x.b ≤ b
  pointer : x.f.size ≤ b

structure Sizes (x : Args) (len pc b : ℕ) : Prop extends Bounds x b where
  host : len.size ≤ b
  start : pc.size ≤ b

def scale (b : ℕ) := 40 + 8*b
def depth (b : ℕ) := 24*(2*b)*b
def stride (b : ℕ) := (depth b+1)*(2*(depth b+1)+1)

/-- Additive allocation, including the concatenation. Only its width
is needed for pricing any of the addresses. -/
def Capacity (b : ℕ) := Nat.pow 2 (27*scale b)

variable {x : Args} {b : ℕ}

theorem Bounds.scale_le (h : Bounds x b) : x.scale ≤ scale b := by
  rw [x.scale_eq, scale]
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  omega

theorem Bounds.rank_le (h : Bounds x b) : (Batch.fromArgs x).n ≤ 16*b := by
  change 15*x.d + (x.l - 15*x.d) ≤ _
  have := h.split
  have := h.current
  omega

theorem Bounds.depth_le (h : Bounds x b) : x.j ≤ depth b :=
  (Nat.sub_le x.levels 1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 24
    (x.ell_le.trans (Nat.mul_le_mul_left 2 h.rank))) h.index)

theorem Bounds.stride_le (h : Bounds x b) :
    (x.j+1)*(2*(x.j+1)+1) ≤ stride b := by
  have := h.depth_le
  unfold stride
  gcongr

theorem Bounds.rank_bits (h : Bounds x b) :
    (Batch.fromArgs x).n.size ≤ 2*scale b :=
  (Setup.size_self _).trans (h.rank_le.trans (by unfold scale; omega))

theorem Bounds.stride_bits (h : Bounds x b) :
    (Front.recordBits 0 (Front.groupBits x.j) x.j).size ≤ 2*scale b+5 := by
  rw [Front.recordBits_eq, zero_add, Front.groupBits]
  have one : (1:ℕ).size ≤ scale b := (by decide : (1:ℕ).size ≤ 40).trans (Nat.le_add_right ..)
  have j := size_add (x.depth_bits.trans h.scale_le) one
  have w := size_mul (by decide : (2:ℕ).size ≤ 2) j
  exact (size_mul j (size_add w (one.trans (by omega)))).trans (by omega)

theorem Bounds.arrivals_bits (h : Bounds x b) : x.arrivals.size ≤ 4*scale b :=
  x.arrivals_bits.trans (Nat.mul_le_mul_left _ h.scale_le)

theorem Bounds.cap_bits (h : Bounds x b) : x.cap.size ≤ 19*scale b :=
  x.cap_bits.trans (Nat.mul_le_mul_left _ h.scale_le)

theorem Bounds.count_bits (h : Bounds x b) : x.reps.size ≤ 4*scale b :=
  x.reps_bits.trans (Nat.mul_le_mul_left _ h.scale_le)

theorem Bounds.slots_bits (h : Bounds x b) : x.slots.size ≤ 23*scale b :=
  x.slots_bits.trans (Nat.mul_le_mul_left _ h.scale_le)

/-- The stride is polynomial even when the number of records is exponential. -/
theorem Bounds.reserve_bits (h : Bounds x b) :
    (reserve (Batch.fromArgs x)).size ≤ 22*scale b := by
  let t := Batch.fromArgs x
  have large : 40 ≤ scale b := Nat.le_add_right ..
  have d : t.d.size ≤ scale b := (Setup.size_self _).trans
    (h.split.trans (by unfold scale; omega))
  have r : t.r.size ≤ scale b := (Setup.size_self _).trans
    ((Nat.sub_le x.l (15*x.d)).trans (h.current.trans (by unfold scale; omega)))
  have j : t.j.size ≤ scale b := x.depth_bits.trans h.scale_le
  have n : t.n.size ≤ 2*scale b := h.rank_bits
  have k : t.k.size ≤ 4*scale b := h.arrivals_bits
  have two : (2:ℕ).size ≤ 2 := by decide
  have small (i : ℕ) (hi : i ≤ 15) : i.size ≤ scale b :=
    (Setup.size_self _).trans (by omega)
  have area := size_mul two (size_mul (size_mul (small 15 le_rfl) d) r)
  have tape := size_mul h.stride_bits k
  have levels := size_mul (size_add j (small 1 (by decide))) n
  have rows := size_mul (size_mul two k)
    (size_add n ((small 10 (by decide)).trans (by omega)))
  have quota := size_mul h.cap_bits (size_add n ((small 4 (by decide)).trans (by omega)))
  have fixed : (2*(15*t.d*t.r) + t.n*t.n).size ≤ 21*scale b+1 :=
    size_add (area.trans (by omega)) ((size_mul n n).trans (by omega))
  have marks := size_add (size_add fixed (n.trans (by omega))) ((size_mul k n).trans (by omega))
  have paths := size_add (size_add (size_add marks (tape.trans (by omega)))
    (k.trans (by omega))) (k.trans (by omega))
  have all := size_add (size_add (size_add paths (levels.trans (by omega)))
    (rows.trans (by omega))) (quota.trans (by omega))
  exact all.trans (by omega)

/-- Total number of high words reserved across the entire batch. -/
def allocation (x : Args) :=
  x.slots*(Batch.fromArgs x).n + x.reps*reserve (Batch.fromArgs x)

theorem last_eq (x : Args) :
    (Batch.fromArgs x).last (reserve (Batch.fromArgs x)) = x.f + allocation x :=
  Nat.add_assoc _ _ _

theorem Bounds.allocation_lt (h : Bounds x b) : allocation x < Capacity b := by
  apply Nat.size_le.mp
  have large : 40 ≤ scale b := Nat.le_add_right ..
  have rows := size_mul h.slots_bits h.rank_bits
  have steps := size_mul h.count_bits h.reserve_bits
  exact (size_add (rows.trans (show _ ≤ 26*scale b by omega))
    (steps.trans (by omega))).trans (by omega)

theorem Bounds.last_le (h : Bounds x b) :
    (Batch.fromArgs x).last (reserve (Batch.fromArgs x)) ≤ x.f + Capacity b := by
  rw [last_eq]
  exact Nat.add_le_add_left h.allocation_lt.le _

theorem Bounds.slots_lt (h : Bounds x b) : x.slots < Capacity b :=
  Nat.size_le.mp (h.slots_bits.trans (by omega))

theorem Bounds.last_bits (h : Bounds x b) :
    ((Batch.fromArgs x).last (reserve (Batch.fromArgs x))).size ≤ 27*scale b+1 := by
  rw [last_eq]
  exact size_add (h.pointer.trans (by unfold scale; omega)) (Nat.size_le.mpr h.allocation_lt)

theorem Capacity_size (b : ℕ) : (Capacity b).size = 27*scale b+1 := Nat.size_pow

theorem scale_rate_zero {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => scale (B n L)) 0 :=
  (const_rate 40).add (scale_rate 8 h)

theorem Capacity_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => (Capacity (B n L)).size) 0 :=
  ((scale_rate 27 (scale_rate_zero h)).add (const_rate 1)).mono
    (fun _ _ => (Capacity_size _).le)

#print axioms Capacity
#print axioms allocation
#print axioms Bounds.reserve_bits
#print axioms Bounds.allocation_lt
#print axioms Bounds.last_bits
#print axioms Capacity_rate
end CVPRelease.VacantRate
