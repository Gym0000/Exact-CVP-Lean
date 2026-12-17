/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.LLLSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A fixed-scale potential for LLL

The multiplier is held fixed across a trajectory. A size-reduction pass
preserves the potential. The change under an adjacent exchange is given
by one local Gram–Schmidt comparison. The potential is used in proofs
and does not enter the executable search.

Adapted from Yiming Gao, `LinftySVP/Layered/Proofs/C5/Arithmetic.lean`,
Apache-2.0. See `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase

variable {ι : Type*} [Fintype ι] {n : ℕ} (D : ℕ) (A : Matrix ι (Fin n) ℚ)

/-- Squared volume of the prefix ending at position i, scaled by a fixed integer. -/
noncomputable def scaledPrefix (i : Fin n) : ℚ :=
  (D : ℚ) ^ (2 * (i.val + 1)) * prefixGramDet A (i.val + 1) i.isLt

/-- Product of the scaled Gram determinants of all nonempty prefixes. -/
noncomputable def lllPotential : ℚ := ∏ i, scaledPrefix D A i

/-- Each factor is positive on an independent family at a positive scale. -/
theorem scaledPrefix_pos (hd : 0 < D) (ha : LinearIndependent ℚ A.col) (i : Fin n) :
    0 < scaledPrefix D A i :=
  mul_pos (pow_pos (Nat.cast_pos.mpr hd) _)
    (gram_det_pos_iff.mpr (linearIndependent_prefixMatrix ha i.isLt))

/-- The empty product is one. -/
theorem lllPotential_empty (B : Matrix ι (Fin 0) ℚ) : lllPotential D B = 1 :=
  Finset.prod_of_isEmpty _

/-- Every independent basis has positive potential, including the empty basis. -/
theorem lllPotential_pos (hd : 0 < D) (ha : LinearIndependent ℚ A.col) :
    0 < lllPotential D A :=
  Finset.prod_pos fun i _ => scaledPrefix_pos D A hd ha i

/-- Size reduction keeps all factors, even in the presence of dependent columns. -/
theorem lllPotential_sizeReduce : lllPotential D (sizeReduce A) = lllPotential D A := by
  simp only [lllPotential, scaledPrefix, prefixGramDet_sizeReduce]

variable {i j : Fin n}

/-- The exact change of potential, stated without division or positivity assumptions. -/
theorem lllPotential_swap_mul (adj : j.val = i.val + 1) :
    lllPotential D (swapColumns A i j) * gsLengthSq A i =
      lllPotential D A * (gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i) := by
  have rest : ∏ a ∈ Finset.univ.erase i, scaledPrefix D (swapColumns A i j) a =
      ∏ a ∈ Finset.univ.erase i, scaledPrefix D A a := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne := (Finset.mem_erase.mp ha).1
    have other : a.val + 1 ≠ j.val := by
      intro eq
      exact hne (Fin.ext (by omega))
    rw [scaledPrefix, scaledPrefix, prefixGramDet_swap_of_ne A adj _ other]
  unfold lllPotential
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (scaledPrefix D A) (Finset.mem_univ i), rest,
    mul_assoc, mul_assoc (∏ a ∈ Finset.univ.erase i, scaledPrefix D A a) (scaledPrefix D A i)]
  apply congrArg ((∏ a ∈ Finset.univ.erase i, scaledPrefix D A a) * ·)
  rw [scaledPrefix, scaledPrefix, mul_assoc, prefixGramDet_swap_mul A adj, ← mul_assoc]

/-- A violated Lovász inequality gives a strict decrease by the specified factor.
The test must refer to this very matrix. -/
theorem lllPotential_swap_lt {δ : ℚ} (hd : 0 < D) (ha : LinearIndependent ℚ A.col)
    (adj : j.val = i.val + 1)
    (bad : gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i < δ * gsLengthSq A i) :
    lllPotential D (swapColumns A i j) < δ * lllPotential D A := by
  apply (mul_lt_mul_iff_left₀ ((linearIndependent_iff_gsLengthSq_pos A).mp ha i)).mp
  rw [lllPotential_swap_mul D A adj, mul_comm δ, mul_assoc]
  exact mul_lt_mul_of_pos_left bad (lllPotential_pos D A hd ha)

end CVPBase
