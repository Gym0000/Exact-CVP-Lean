import ExactCVP.ReleaseScaledWeightsRead

/-!
# Keeping the source and table through repeated reads

The producer protects the three input arrays unconditionally. When the
leaf is appended, placing its two writable vectors outside the source
also protects the original matrix and target. The following contiguous
layout reserves all five output words per child across the leaf as well.
-/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Layered.Main.Impl.Kit
open EndLeaf (Request)
open WeightJoin (rowBase scoreBase sums limit)

variable {m d r k p dst : ℕ} {a : PickRow.Bases}
    {u v : Memory}

/-- The whole arena, including all unused zero weights, is read-only
after the adapter returns. -/
theorem kept_by_leaf {n o N : ℕ} (hk : k ≤ n)
    (protectedArea : EndLeaf.Protected a dst n p (limit o N - p))
    (fr : SameOutside (EndLeaf.writes a dst n k) u v)
    (i : ℕ) (lo : p ≤ i) (hi : i < limit o N) : v i = u i := by
  have eq := protectedArea.cell fr hk (j := i-p) (by omega)
  rwa [Nat.add_sub_of_le lo] at eq

/-- Apply directly to the prefix frame of the composed charge. -/
theorem kept_source {n o N : ℕ} (hk : k ≤ n)
    (protectedArea : EndLeaf.Protected a dst n p (limit o N - p))
    (fr : SameOutside (buildWrites o N ∪ EndLeaf.writes a dst n k) u v)
    (i : ℕ) (lo : p ≤ i) (hi : i < o) : v i = u i := by
  have high := protectedArea.high
  have fit : i-p < limit o N - p := by
    unfold limit sums WeightJoin.weights WeightJoin.pairs
    omega
  have inside : i ∈ rg p (limit o N - p) := mem_rg.mpr ⟨lo, by omega⟩
  have first := Finset.disjoint_right.mp protectedArea.tmp inside
  have second := Finset.disjoint_right.mp protectedArea.out inside
  have away : i ∉ EndLeaf.writes a dst n k := by
    rw [EndLeaf.writes_eq hk, Finset.mem_union, Finset.mem_union]
    rintro (bank | hit | hit)
    · have := EndLeaf.bank_low bank
      omega
    · exact first hit
    · exact second hit
  apply fr
  rw [Finset.mem_union]
  refine not_or_intro ?_ away
  simp only [buildWrites, bridgeWrites, Finset.mem_union, WeightJoin.mem_writes, mem_rg]
  omega

/-- The cache rows, width pairs, tape, shear and two vectors follow the
builder's last inclusive sum. -/
def packed (p : ℕ) (q : Request d r m k) : PickRow.Bases :=
  let n := 15*d+r
  let N := q.xs.length
  let rows := limit (scoreBase p m (n-k) N) N
  let qs := rows+k*(2+2*n)
  let src := qs+2*k
  let vec := src+q.reader.count+n*n
  bases p q src vec rows qs

def packedMatrix (p : ℕ) (q : Request d r m k) := (packed p q).src + q.reader.count
def packedDest (p : ℕ) (q : Request d r m k) := (packed p q).vec + (15*d+r)

theorem packed_layout (high : 258 ≤ p) (q : Request d r m k) (tape : Scalar.Tape q.reader.count) :
    let a := packed p q
    let mat := packedMatrix p q
    let dst := packedDest p q
    let o := scoreBase p m (15*d+r-k) q.xs.length
    Matching p q a ∧ EndLeaf.Layout (q.withTape tape) a mat dst ∧ Apart q a mat o ∧
      EndLeaf.Protected a dst (15*d+r) p (limit o q.xs.length - p) := by
  intro a mat dst o
  have len : (q.withTape tape).leaf.length = q.reader.count := q.length
  have list : (q.withTape tape).leaf.xs = q.xs := rfl
  refine ⟨⟨rfl,rfl⟩, ⟨?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_⟩, ⟨by omega,?_,?_⟩⟩
  · constructor
    all_goals
      simp only [a, packed, bases, len, list, limit, sums, WeightJoin.weights, WeightJoin.pairs,
        scoreBase, rowBase, WeightJoin.targetBase]
      first | omega | (apply apart_disjoint; unfold apart; omega)
  · constructor
    all_goals
      simp only [a, dst, packedDest, packed, bases, len, list, limit, sums, WeightJoin.weights,
        WeightJoin.pairs, scoreBase, rowBase, WeightJoin.targetBase]
      first | omega | (apply apart_disjoint; unfold apart; omega)
  all_goals
    simp only [a, dst, mat, o, packedDest, packedMatrix, packed, bases, limit, sums,
      WeightJoin.weights, WeightJoin.pairs, scoreBase, rowBase, WeightJoin.targetBase]
    first | omega | (apply apart_disjoint; unfold apart; omega)

#print axioms kept_by_leaf
#print axioms kept_source
#print axioms packed_layout

end CVPRelease.ScaledWeights
