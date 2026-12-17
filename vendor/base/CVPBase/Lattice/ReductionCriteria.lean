/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.SizeReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local reduction conditions and adjacent Gram–Schmidt lengths

The numerical Lovász test and size reduction together give an adjacent
bound. At parameter 3/4 this is the length guarantee used in the SVP
development. This module states implications of the conditions. It does
not assert that size reduction alone achieves the Lovász test.

See Lenstra, Lenstra and Lovász, Math. Ann. 261 (1982), 515–534, and
Yiming Gao, `LinftySVP/Literature/LLL.lean`, Apache-2.0. See `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase

variable {ι : Type*} [Fintype ι] {n : ℕ} {A : Matrix ι (Fin n) ℚ}

/-- The Lovász inequality at every adjacent pair for the given parameter.
The predicate itself imposes no independence or parameter-range condition. -/
def LovaszCondition (A : Matrix ι (Fin n) ℚ) (δ : ℚ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 →
    δ * gsLengthSq A i ≤ gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i

/-- Size reduction costs at most one quarter in the adjacent squared-length bound. -/
theorem IsSizeReduced.adjacent_bound (hs : IsSizeReduced A) {δ : ℚ}
    (hl : LovaszCondition A δ) (i j : Fin n) (hij : j.val = i.val + 1) :
    (δ - 1 / 4) * gsLengthSq A i ≤ gsLengthSq A j := by
  have h := hs i j (show i.val < j.val by omega)
  have hsq : gsCoeff A i j ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
    sq_le_sq.mpr (h.trans (le_abs_self _))
  linarith only [hl i j hij, mul_le_mul_of_nonneg_right hsq (gsLengthSq_nonneg A i)]

/-- At parameter 3/4 every squared length is at most twice its successor. -/
theorem IsSizeReduced.adjacent_three_quarters (hs : IsSizeReduced A)
    (hl : LovaszCondition A (3 / 4)) (i j : Fin n) (hij : j.val = i.val + 1) :
    gsLengthSq A i ≤ 2 * gsLengthSq A j := by
  linarith only [hs.adjacent_bound hl i j hij]

end CVPBase
