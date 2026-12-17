import ExactCVP.ReleaseWeightJoinWire

/-! # Boundary calls, including a zero stride and the smallest nonempty table -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

namespace Boundary

open WeighAll.Boundary (equal_prefix equal_weight)

variable {p m l k b : ℕ} {B : Basis m l} {t : Fin m → ℚ} {Q : ℚ} {s : Memory}
    {xs : List (Coeff (l-k))} {pos : 0 < xs.length}

/-- Tied projected scores have full mass in each physical cell. -/
theorem tied (res : Result p B t k xs pos Q b s) (hq : 0 < Q)
    (eq : ∀ i j, xs.get i = xs.get j) :
    let o := scoreBase p m (l-k) xs.length
    (∀ i : Fin xs.length, s (weights o xs.length+i.val) = (2 : ℤ)^b ∧
      s (sums o xs.length+i.val) = ((i.val+1 : ℕ) : ℤ) * 2^b) ∧
      s 25 = (xs.length : ℤ)*2^b := by
  intro o
  let v := Weighted.input B t k xs.get
  have same (i j : Fin xs.length) : WeighAll.values v i = WeighAll.values v j := by
    simp only [v, WeighAll.values, Weighted.input, eq i j]
  have hq' : 0 < (Fraction.ofRat Q).value := by simpa using hq
  have cells (i : Fin xs.length) :
      s (sums o xs.length+i.val) = ((i.val+1 : ℕ) : ℤ) * 2^b := by
    rw [res.built.cell]
    change (Prefix.mass _ _ : ℤ) = _
    rw [equal_prefix pos hq' same b _ i.isLt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨fun i => ⟨?_, cells i⟩, ?_⟩
  · rw [res.built.table.cell, equal_weight pos hq' same, Nat.cast_pow, Nat.cast_ofNat]
  · rw [← res.built.last, cells ⟨xs.length-1, by omega⟩]
    simp only [Nat.sub_add_cancel pos]

/-- At the full cut every child vector is empty. The score destination may
start exactly at the child pointer, as the child array occupies no words. -/
theorem zero_stride {ys : List (Coeff (l-l))} (full : LinearIndependent ℚ B.col)
    (pos : 0 < ys.length) (hq : 0 < Q) (hb : 0 < b) (high : 258 ≤ p)
    (entry : Input p B t l ys Q b s) :
    let o := scoreBase p m (l-l) ys.length
    let W := window o ys.length (inputBits B t l ys) m (l-l) (bits (GramScale.common B t l))
      (ScalarBounds.ratBits Q) b
    Runs W text s (ticks m (l-l) ys.length b) (writes o ys.length) (fun u =>
      u 224 = (o : ℤ) ∧ u 231 = 0 ∧ u 25 = (ys.length : ℤ)*2^b ∧
      ∀ i : Fin ys.length, u (weights o ys.length+i.val) = (2 : ℤ)^b ∧
        u (sums o ys.length+i.val) = ((i.val+1 : ℕ) : ℤ)*2^b) := by
  intro o W
  have same (i j : Fin ys.length) : ys.get i = ys.get j := by
    funext a
    have := a.isLt
    omega
  apply (runs (W := W) full le_rfl pos hq hb high le_rfl (input_bounds ..) le_rfl entry).result
  intro u _ res
  obtain ⟨cells, total⟩ := tied res hq same
  refine ⟨res.rowPtr.trans ?_, res.entry.header.stride.trans ?_, total, cells⟩
  · simp [o, scoreBase]
  · simp

/-- A singleton requires no constraint on its score or on the old accumulator. -/
theorem singleton {z : Coeff (l-k)} (full : LinearIndependent ℚ B.col)
    (hk : k ≤ l) (hq : 0 < Q) (hb : 0 < b) (high : 258 ≤ p)
    (entry : Input p B t k [z] Q b s) :
    let o := scoreBase p m (l-k) 1
    let W := window o 1 (inputBits B t k [z]) m (l-k) (bits (GramScale.common B t k))
      (ScalarBounds.ratBits Q) b
    Runs W text s (ticks m (l-k) 1 b) (writes o 1) (fun u =>
      u (o+2) = GramScale.common B t k * GramScale.common B t k ∧
      u (o+3) = (2 : ℤ)^b ∧ u (o+4) = (2 : ℤ)^b ∧ u 25 = (2 : ℤ)^b ∧
      u (o+5) = s (o+5)) := by
  intro o W
  have pos : 0 < [z].length := Nat.zero_lt_one
  apply (runs (W := W) full hk pos hq hb high le_rfl (input_bounds ..) le_rfl entry).result
  intro u fr res
  have eq (i j : Fin [z].length) : [z].get i = [z].get j := by
    rw [show i = j from Subsingleton.elim (α := Fin 1) i j]
  obtain ⟨cells, total⟩ := tied res hq eq
  obtain ⟨weight, sum⟩ := cells ⟨0, pos⟩
  refine ⟨(res.fields full hk ⟨0, pos⟩).2.2, weight, ?_, ?_, ?_⟩
  · simpa [sums, weights, pairs, o, Nat.add_assoc] using sum
  · simpa using total
  · have lo : 258 ≤ o := by unfold o scoreBase rowBase targetBase; omega
    exact high_frame fr (o+5) (by omega) (Or.inr le_rfl)

end Boundary

#print axioms Boundary.tied
#print axioms Boundary.zero_stride
#print axioms Boundary.singleton
end CVPRelease.WeightJoin
