import ExactCVP.ReleaseHeadRateCost

/-! # Exact storage between the old cursor and the selected batch

There are two rectangular copies, a square, its diagonal and, in
cached mode only, c reverse rows. The single tape and temporary vector
are shared by all marks. The destination bank grows by k whole rows.
-/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args keyed)
open ForestLoop (Batch)
open FreshForest (job tables offset)
open CVP.BinaryFiber (Maps)

variable {D c b pc : ℕ} {a : Args} {t : Batch} {q : Request t.d t.r D c}
  {mode : Bool} {M : Maps (15*t.d) t.r}

/-- Length of the new arrays ending at the base of the leaf tape. -/
def arrays (mode : Bool) (d r c : ℕ) :=
  let n := 15*d+r
  2*(15*d*r) + n*n + n + (if mode then c*(2+2*n) else 0)

def overhead (mode : Bool) (t : Batch) (q : Request t.d t.r D c) :=
  arrays mode t.d t.r c + q.reader.count + t.n

def allocationBound (b : ℕ) :=
  2*(b*b) + b*b + b + b*(2+2*b) + tapeBound b + b

theorem free_eq (mode : Bool) (t : Batch) (a : Args) (c : ℕ) :
    (tables mode t a c).free = a.p + arrays mode t.d t.r c := by
  have e : (a.draw t.d t.r).next =
      a.p+2*(15*t.d*t.r)+t.n*t.n+t.n := MatrixDraw.Params.next_eq _
  cases mode <;>
    simp only [tables,TreeHead.Args.bases,TreeHead.Cached.bases,Bool.false_eq_true,
      ite_false,ite_true,e,arrays,ShearRAM.rowLen,Batch.n] <;> omega

/-- All endpoints, including those for k = 0 or n = 0. -/
theorem allocation (mode : Bool) (a : Args) (q : Request t.d t.r D c)
    (pc : ℕ) (M : Maps (15*t.d) t.r) :
    let J := job mode t a q pc M
    J.a.src = a.p + arrays mode t.d t.r c ∧
    J.a.vec = J.a.src + q.reader.count ∧ J.dst = J.a.vec + t.n ∧
    J.dst = a.p + overhead mode t q ∧
    J.stop = a.p + overhead mode t q + a.k*t.n ∧ J.stop = J.dst + a.k*t.n := by
  intro J
  have e : J.dst = a.p + overhead mode t q := by
    change (tables mode t a c).free + q.reader.count + t.n = _
    rw [free_eq,overhead,add_assoc,add_assoc,add_assoc]
  exact ⟨free_eq ..,rfl,rfl,e,congrArg (· + a.k*t.n) e,rfl⟩

/-- The non-output increment is independent of every cursor and
counter. In particular it can be priced once before the forest. -/
theorem overhead_le (s : ReaderSize q b) (full : LinearIndependent ℚ q.A.col)
    (pos : 0 < q.Q) (mode : Bool) : overhead mode t q ≤ allocationBound b := by
  have n : t.n ≤ b := s.rank
  have e : 15*t.d ≤ b := (Nat.le_add_right ..).trans n
  have f : t.r ≤ b := (Nat.le_add_left ..).trans n
  have rows : (if mode then c*(2+2*t.n) else 0) ≤ b*(2+2*b) := by
    split
    · exact Nat.mul_le_mul s.cut (by omega)
    · exact Nat.zero_le _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul e f)) (Nat.mul_le_mul n n))
    n) rows) (s.tape full pos)) n

theorem free_bits (mode : Bool) (a : Args) (q : Request t.d t.r D c) :
    (tables mode t a c).free.size ≤
      TreeHead.Cached.frontierBits a t.n + 2*t.n.size + 4 := by
  cases mode
  · have h : (a.draw t.d t.r).next.size ≤ TreeHead.Cached.frontierBits a t.n :=
      MatrixDraw.next_bits _
    exact (h.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  · exact TreeHead.Cached.frontier_le a q

theorem budget_le (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (mode : Bool) :
    LeafPorts.budget q (tables mode t a c) a.k (pc+offset mode) ≤ portBound b := by
  have code : (pc+offset mode).size ≤ pc.size+10 := by
    cases mode
    · exact (TreeHead.pc_bits (i := 130) (by decide)).trans (Nat.le_succ _)
    · exact TreeHead.Cached.pc_le pc
  have w := free_bits (t := t) mode a q
  refine le_trans ?_ (s.ports x full pos)
  simp only [LeafPorts.budget,TreeHead.Cached.portBound,Batch.n] at w ⊢
  omega

theorem destination_bits (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (mode : Bool)
    (M : Maps (15*t.d) t.r) : (job mode t a q pc M).dst.size ≤ portBound b := by
  let B := tables mode t a c
  have rad := (LeafPorts.radius_le pos B a.k (pc+offset mode)).trans
    (budget_le (t := t) s x full pos mode)
  have last := ((LeafPorts.params q B a.k).lengths (LeafPorts.mass_pos pos)).2.2.2.2.2
  rw [LeafPorts.Params.dst,LeafPorts.Params.vec,LeafPorts.length_eq] at last
  refine last.trans (le_trans ?_ rad)
  unfold LeafPorts.Params.radius
  omega

def addressBound (b : ℕ) := portBound b + 2*b + 1

/-- Endpoints and the bit length at every intermediate destination.
There is no ratio or division by rank. -/
structure Allocation (J : LeafBatch.Job t.d t.r D c) (a : Args) (b : ℕ) : Prop where
  start : a.p ≤ J.dst
  destination : J.dst ≤ a.p + allocationBound b
  stop : J.stop = J.dst + a.k*t.n
  top : J.stop ≤ a.p + allocationBound b + a.k*t.n
  dstBits : J.dst.size ≤ portBound b
  ptrBits : ∀ i ≤ J.k, (J.ptr i).size ≤ addressBound b
  stopBits : J.stop.size ≤ addressBound b

theorem allocate (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (mode : Bool)
    (M : Maps (15*t.d) t.r) :
    Allocation (t := t) (job mode t a q pc M) a b := by
  let J := job mode t a q pc M
  obtain ⟨_,_,_,dst,_,stop⟩ := allocation (t := t) mode a q pc M
  have dstBits := destination_bits (t := t) s x full pos mode M
  have endAt := dst.trans_le (Nat.add_le_add_left (overhead_le (t := t) s full pos mode) a.p)
  have ptrBits : ∀ i ≤ J.k, (J.ptr i).size ≤ addressBound b := by
    intro i hi
    have := s.rank
    have marks : J.k.size ≤ b := x.marks
    have small : J.dst.size ≤ portBound b := dstBits
    refine (J.ptr_bits hi).trans ?_
    unfold addressBound
    omega
  exact ⟨dst.symm ▸ Nat.le_add_right ..,endAt,stop,
    stop.trans_le (Nat.add_le_add_right endAt _),dstBits,ptrBits,ptrBits _ le_rfl⟩

#print axioms arrays
#print axioms overhead
#print axioms allocationBound
#print axioms addressBound
#print axioms free_eq
#print axioms allocation
#print axioms overhead_le
#print axioms free_bits
#print axioms budget_le
#print axioms destination_bits
#print axioms allocate

end CVPRelease.HeadRate
