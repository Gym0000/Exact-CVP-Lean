import ExactCVP.ReleaseScaledWeightsDirty

/-! # Ties, empty suffixes and the smallest nonempty input -/

namespace CVPRelease.ScaledWeights.Boundary

open LinftySVP.Algorithm (Memory bits)
open GramCore (Data Column)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis Coeff)
open WeightJoin (weights sums scoreBase window ticks writes text precision)
open GramRebase (projected scale)

variable {m h N p b d r n k : ℕ} {u : Memory} {Q : ℚ} {S : ℤ}
    {M : Split.IntTable m h} {v : Column m} {Z : Split.IntTable N h} {ne : 0 < N}

/-- Every ID receives a full weight if the scores tie, even if the rows differ. -/
theorem tied (out : Result p M v Z S Q b ne u) (hq : 0 < Q)
    (tie : ∀ i j, numerator M v (Z i) = numerator M v (Z j)) :
    let o := scoreBase p m h N
    (∀ i : Fin N, u (weights o N+i.val) = (2 : ℤ)^b ∧
      u (sums o N+i.val) = ((i.val+1 : ℕ) : ℤ) * 2^b) ∧ u 25 = (N : ℤ)*2^b := by
  intro o
  have same (i j : Fin N) : WeighAll.values (fractions M v Z S) i =
      WeighAll.values (fractions M v Z S) j := by
    simp only [WeighAll.values, fractions, tie i j]
  have hv : 0 < (WeighAll.Fraction.ofRat Q).value := by simpa using hq
  have cells (i : Fin N) : u (sums o N+i.val) = ((i.val+1 : ℕ) : ℤ)*2^b := by
    rw [out.built.cell]
    change (Prefix.mass _ _ : ℤ) = _
    rw [WeighAll.Boundary.equal_prefix ne hv same b _ i.isLt,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨fun i => ⟨?_, cells i⟩, ?_⟩
  · rw [out.built.table.cell, WeighAll.Boundary.equal_weight ne hv same, Nat.cast_pow, Nat.cast_ofNat]
  · rw [← out.built.last, cells ⟨N-1, by omega⟩]
    simp only [Nat.sub_add_cancel ne]

variable {U : Data m (15*d+r)} {rhs : Column m} {D : ℤ}
    {A : Basis m (15*d+r)} {t : Fin m → ℚ}

theorem full_cut {xs : List (Coeff (15*d+r-(15*d+r)))}
    (hrep : GramRebase.Represents U rhs D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < xs.length) (hq : 0 < Q) (high : 258 ≤ p)
    (entry : Input p U rhs D (15*d+r) xs Q (precision xs.length n) u) :
    let l := 15*d+r
    let o := scoreBase p m (l-l) xs.length
    let b := precision xs.length n
    let w := inputBits (projected U rhs l) (GramCore.run U rhs l).target xs.get
    let W := window o xs.length w m (l-l) (bits (scale U rhs D l)) (ScalarBounds.ratBits Q) b
    Runs W text u (ticks m (l-l) xs.length b) (writes o xs.length) (fun z =>
      z 224 = (o : ℤ) ∧ z 231 = 0 ∧ z 25 = (xs.length : ℤ)*2^b ∧
      ∀ i : Fin xs.length, z (weights o xs.length+i.val) = (2 : ℤ)^b ∧
        z (sums o xs.length+i.val) = ((i.val+1 : ℕ) : ℤ)*2^b) := by
  intro l o b w W
  apply (of_input hrep full le_rfl pos hq high entry).result
  intro z _ res
  have same (i j : Fin xs.length) : xs.get i = xs.get j := by
    funext a
    have := a.isLt
    omega
  obtain ⟨cells, total⟩ := tied res.physical hq (fun i j => by rw [same i j])
  refine ⟨res.physical.rowPtr.trans ?_, res.physical.entry.header.stride.trans ?_, total, cells⟩
  · simp [o, l, scoreBase]
  · simp

theorem singleton {x : Coeff (15*d+r-k)}
    (hrep : GramRebase.Represents U rhs D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ 15*d+r) (hq : 0 < Q) (high : 258 ≤ p)
    (entry : Input p U rhs D k [x] Q (precision 1 n) u) :
    let h := 15*d+r-k
    let o := scoreBase p m h 1
    let b := precision 1 n
    let S := scale U rhs D k
    let w := inputBits (projected U rhs k) (GramCore.run U rhs k).target [x].get
    let W := window o 1 w m h (bits S) (ScalarBounds.ratBits Q) b
    Runs W text u (ticks m h 1 b) (writes o 1) (fun z =>
      z (o+2) = S*S ∧ z (o+3) = (2 : ℤ)^b ∧ z (o+4) = (2 : ℤ)^b ∧
      z 25 = (2 : ℤ)^b ∧ z (o+5) = u (o+5)) := by
  intro h o b den w W
  have pos : 0 < [x].length := Nat.zero_lt_one
  apply (of_input (n := n) hrep full hk pos hq high entry).result
  intro z fr res
  obtain ⟨cells, total⟩ := tied res.physical hq
    (fun i j => by rw [show i = j from Subsingleton.elim (α := Fin 1) i j])
  obtain ⟨weight, sum⟩ := cells ⟨0, pos⟩
  refine ⟨(res.physical.fields ⟨0, pos⟩).2.2, weight, ?_, ?_, ?_⟩
  · simpa [sums, weights, WeightJoin.pairs, o, Nat.add_assoc] using sum
  · simpa using total
  · have lo : 258 ≤ o := by unfold o scoreBase WeightJoin.rowBase WeightJoin.targetBase; omega
    exact WeightJoin.high_frame fr (o+5) (by omega) (Or.inr le_rfl)

#print axioms tied
#print axioms full_cut
#print axioms singleton

end CVPRelease.ScaledWeights.Boundary
