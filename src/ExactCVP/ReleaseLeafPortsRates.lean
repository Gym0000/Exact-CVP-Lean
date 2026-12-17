import ExactCVP.ReleaseLeafPortsBatch
import ExactCVP.ReleaseLeafPortsPacked

/-! # Eliminating computed addresses from the cost of the combined call -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

theorem pointer_bits (hq : 0 < q.Q) (b : Layout q a) (k pc : ℕ) :
    EndLeaf.baseBits (bases q a) a.mat (dest q a) (pc+63) ≤ 9*budget q a k pc := by
  let B := budget q a k pc
  have bd : (params q a k).width (mass q) ≤ B :=
    le_trans (by unfold Params.radius; omega) (radius_le hq a k pc)
  have dst : (dest q a).size ≤ B := by
    have endAt := ((params q a k).lengths (mass_pos hq)).2.2.2.2.2
    rw [Params.dst,Params.vec,length_eq] at endAt
    exact endAt.trans bd
  have vec : (a.free + q.reader.count).size ≤ B :=
    (Nat.size_le_size (Nat.le_add_right _ (15*d+r))).trans dst
  have free : a.free.size ≤ B := (Nat.size_le_size (Nat.le_add_right ..)).trans vec
  have cap {p l : ℕ} (e : p+l ≤ a.free) : p.size ≤ B :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans e)).trans free
  have ptr : (pc+63).size ≤ B := by
    have := Params.sum_bits pc 63
    have : Nat.size 63 = 6 := rfl
    unfold B budget
    omega
  have := cap b.sums
  have := cap b.records
  have := cap b.rows
  have := cap b.pairs
  have := cap b.matrix
  change _ ≤ 9*B
  simp only [EndLeaf.baseBits,PickRow.baseBits,ScalarBounds.bits_eq_size,bases]
  omega

/-- In the contiguous variant, even the end of all child records is
charged through the binary length of the number of records. -/
theorem packed_bits (p n c N : ℕ) :
    (packed p n c N).free.size ≤ p.size + 2*N.size + 4*n.size + 2*c.size + 16 := by
  have h := Nat.size_le_size (Nat.sub_le n c)
  have : Nat.size 2 = 2 := rfl
  have := Params.product_bits N (n-c)
  have := Params.product_bits 2 n
  have := Params.product_bits 2 c
  have := Params.sum_bits 2 (2*n)
  have := Params.product_bits c (2+2*n)
  have := Params.product_bits n n
  have := Params.sum_bits p N
  have := Params.sum_bits (p+N) (N*(n-c))
  have := Params.sum_bits (p+N+N*(n-c)) (c*(2+2*n))
  have := Params.sum_bits (p+N+N*(n-c)+c*(2+2*n)) (2*c)
  have := Params.sum_bits (p+N+N*(n-c)+c*(2+2*n)+2*c) (n*n)
  simp only [packed]
  omega

/-- Field and child widths are the intrinsic bounds of the request.
Neither the tape length nor the computed pointers occur here. -/
def combinedRadius (q : Request d r D c) (a : Bases) (k pc : ℕ) :=
  9*budget q a k pc + 2*(15*d+r) + q.nOrig^3 + q.xs.length.size +
    EndLeaf.fieldWidth q.base + EndLeaf.childWidth q.base + q.J + k.size + 16

theorem combined_radius (hq : 0 < q.Q) (b : Layout q a) (k pc : ℕ) :
    (job q a k pc).R ≤ combinedRadius q a k pc := by
  have ptr := pointer_bits hq b k pc
  have log : q.xs.length.size = Nat.log 2 q.xs.length + 1 := q.base.leaf.log_size
  rw [LeafBatch.Job.radius_eq]
  simp only [combinedRadius,job,show pc+35+28 = pc+63 from rfl]
  omega

/-- The fixed prologue adds one cubic charge in the bit budget. There is one
linear factor in the mark count for producing the returned records. -/
theorem input_cost (hq : 0 < q.Q) (b : Layout q a) (k pc : ℕ) :
    let R := combinedRadius q a k pc
    fuel q a k pc ≤ 29+7*(2*q.xs.length.size+q.nOrig^3+3) +
      (k+1)*(LeafBatch.tickFactor * R^5) ∧
    time q a k pc ≤ fee (budget q a k pc) + (k+1)*(LeafBatch.timeFactor * R^21) := by
  obtain ⟨steps,price⟩ := batch_polynomial hq a k pc
  have h := combined_radius hq b k pc
  exact ⟨steps.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))) _),
    price.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))) _)⟩

/-- If desired the input stride width can itself be eliminated using the
intrinsic field-width estimate and the actual reservation formula. -/
theorem stride_bits (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) :
    (stride q).size ≤ 4*EndLeaf.fieldWidth q.base + 6*q.nOrig^3 + c + 91 := by
  have h : q.base.leaf.w ≤ EndLeaf.fieldWidth q.base :=
    EndLeaf.reservation (c := q.base) (EndLeaf.chart full hq)
  have hw : q.base.leaf.w ≤ VarianceRAM.rawWidth (EndLeaf.fieldWidth q.base) := by
    unfold VarianceRAM.rawWidth
    omega
  exact (VarianceRAM.stride_bits hw c q.base.leaf.p).1.trans_eq (VarianceRAM.width_eq ..)

#print axioms pointer_bits
#print axioms packed_bits
#print axioms combined_radius
#print axioms input_cost
#print axioms stride_bits

end CVPRelease.LeafPorts
