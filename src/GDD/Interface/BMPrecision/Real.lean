module

public import GDD.Interface.BMPrecision
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Real-valued precision specifications used to relate the integer BM schedule to the failure budget. -/

public section

namespace GDD.FiniteCode

open scoped Real

/-- A dyadic step with the prescribed number of fractional bits. -/
@[expose] noncomputable def dyadicStep (bits : ℕ) : ℝ := ((2 : ℝ) ^ bits)⁻¹

/-- A natural upper integer bound on a base-two logarithm. -/
@[expose] noncomputable def logBits (x : ℝ) : ℕ := ⌈Real.logb 2 x⌉₊

/-- The scale depends only on the maximum padded dimension, the cap `D` on
Gaussian draws, the cap `U` on incidences, and the tolerance `δ`. -/
@[expose] noncomputable def precisionScale (δ : ℝ) (d D U : ℕ) : ℕ :=
  8 + d + logBits (1 / δ) + logBits ((D : ℝ) + 1) + logBits ((U : ℝ) + 2)

/-- A bound on the norms used in the finite descriptor's guards. -/
@[expose] noncomputable def normCap (d L : ℕ) : ℝ := 2 * (d : ℝ) * truncation L

end GDD.FiniteCode
