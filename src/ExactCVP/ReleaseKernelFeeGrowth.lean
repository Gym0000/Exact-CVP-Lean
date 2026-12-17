import ExactCVP.ReleaseGroupKernel
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseRectEnvelope

/-!
# Additive space for one linked orientation

The two list lengths contribute to the initial materialization. The quota
alone bounds how often a slice and a rectangle can allocate. The width
certificate for this calculation contains no address, PC or program length.
-/

namespace CVPRelease.KernelFee

open CVP.Parameters (Cost HasRate)
open GroupGate (Data)
open WalkFinish (sum_size product_size)
open LinkRate (const_rate scale_rate rank_rate)

variable {m n w b len pc : ℕ} {D : Data m n}

/-- Scalar bounds sufficient for allocation, even on a failed first gate. -/
structure GrowthSizes (D : Data m n) (w b : ℕ) : Prop where
  rows : m ≤ b
  words : w ≤ b
  left : D.u.size ≤ b
  right : D.v.size ≤ b

/-- Bounds for pricing a kernel at an arbitrary position in its host.
No validity, ordering or content condition is imposed on either list. -/
structure Sizes (D : Data m n) (w pc len b : ℕ) : Prop extends GrowthSizes D w b where
  rank : n ≤ b
  pointer : D.p.size ≤ b
  site : pc.size ≤ b
  host : len.size ≤ b

/-- Exponent for the additive space cap. -/
def growthBits (n b : ℕ) := 24 * (n + b + 5)

/-- A bound on the number of additional cells, independent of the schedule
and of the numerical value and bit length of the old free address. -/
def G (n b : ℕ) := Nat.pow 2 (growthBits n b)

theorem size_self (x : ℕ) : x.size ≤ x :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem quota_bits (D : Data m n) : D.Q.size ≤ n + 10 :=
  JoinEnvelope.limit_bits D.c n

theorem factor_bits (d : GrowthSizes D w b) :
    (D.Q + D.u + D.v + 1).size ≤ n + b + 13 := by
  have q := quota_bits D
  have u := d.left
  have v := d.right
  have a := sum_size D.Q D.u
  have z := sum_size (D.Q + D.u) D.v
  have last : (D.Q + D.u + D.v + 1).size ≤ max (D.Q + D.u + D.v).size 1 + 1 :=
    sum_size _ 1
  omega

/-- The physical slice and the two independent deduplication passes. -/
theorem cells_bits (D : Data m n) :
    (GroupVisit.cells D).size ≤ n + m + 15 := by
  have q := quota_bits D
  have r := (product_size D.Q m).trans (Nat.add_le_add q (size_self m))
  have a : (4 * (D.Q*m)).size ≤ 3 + (D.Q*m).size := product_size 4 _
  have z : (12 * D.Q).size ≤ 4 + D.Q.size := product_size 12 _
  exact (sum_size ..).trans (by omega)

theorem capacity_bits (D : Data m n) (w : ℕ) :
    (RectEnvelope.capacity D.c n m w w).size ≤ 22*n + 12*m + 12*w + 106 := by
  apply (RectEnvelope.capacity_size ..).trans
  unfold RectEnvelope.projected
  omega

theorem increment_bits (D : Data m n) (w : ℕ) :
    (GroupVisit.increment D w).size ≤ 22*n + 12*m + 12*w + 107 := by
  have a := cells_bits D
  have z := capacity_bits D w
  exact (sum_size ..).trans (by omega)

/-- This sharper numerical decomposition keeps the exact quota and counts. -/
theorem growth_split (D : Data m n) (w : ℕ) :
    GroupKernel.growth D w ≤
      (D.Q + D.u + D.v + 1) * JoinEnvelope.reserve m n +
        D.Q * GroupVisit.increment D w :=
  Nat.add_le_add_right (JoinEnvelope.allocation ..) _

theorem growth_size (d : GrowthSizes D w b) :
    (GroupKernel.growth D w).size ≤ growthBits n b := by
  have f := factor_bits d
  have a := (product_size (D.Q + D.u + D.v + 1) (JoinEnvelope.reserve m n)).trans
    (Nat.add_le_add f (size_self _))
  have z := (product_size D.Q (GroupVisit.increment D w)).trans
    (Nat.add_le_add (quota_bits D) (increment_bits D w))
  have hm := d.rows
  have hw := d.words
  apply (Nat.size_le_size (growth_split D w)).trans
  apply (sum_size ..).trans
  unfold growthBits
  unfold JoinEnvelope.reserve at a ⊢
  omega

theorem growth_lt (d : GrowthSizes D w b) : GroupKernel.growth D w < G n b :=
  Nat.size_le.mp (growth_size d)

theorem growth_le (d : GrowthSizes D w b) : GroupKernel.growth D w ≤ G n b :=
  (growth_lt d).le

theorem G_size (n b : ℕ) : (G n b).size = growthBits n b + 1 := Nat.size_pow

theorem G_size_rate_of_rank {N B : Cost} (hn : HasRate N 0) (hb : HasRate B 0) :
    HasRate (fun i j => (G (N i j) (B i j)).size) 0 := by
  simp only [G_size]
  exact (scale_rate 24 ((hn.add hb).add (const_rate 5))).add (const_rate 1)

theorem G_size_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => (G n (B n L)).size) 0 :=
  G_size_rate_of_rank rank_rate hb

/-- Any frontier within the allocation, including a partial or failed
visit, costs at most this many bits. -/
theorem frontier_bits {f : ℕ} (d : GrowthSizes D w b) (ptr : D.p.size ≤ b)
    (le : f ≤ D.p + GroupKernel.growth D w) :
    f.size ≤ growthBits n b + 1 := by
  have g := growth_size d
  apply (Nat.size_le_size le).trans
  apply (sum_size ..).trans
  unfold growthBits at *
  omega

#print axioms growthBits
#print axioms G
#print axioms growth_split
#print axioms growth_le
#print axioms G_size_rate
#print axioms frontier_bits

end CVPRelease.KernelFee
