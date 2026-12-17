module

public import GDD.Spec.Machine
public import GDD.Lattice.Count
public import GDD.Numeric.Definitions

/-! # Top-level specification: SVP on the charged word RAM

The machine is the charged word RAM of `GDD.Spec.Machine` (the existing
transitions, with time counting word instructions including the final halt and space counting peak dense bits up to
the highest address used); binary input `encodeBasis`, word size `wordSize c n m = c·(n + Nat.size m + 1)`; both
observations use the time bound as fuel, so every execution must halt within it.

* Input: `n ≥ 1` and a nonsingular rational square matrix `B` (`ValidInput`); the lattice is `L = B ℤⁿ`.
* `Legal B out` (`LegalVector`): the output decodes to `v = B z ≠ 0` with `z ∈ ℤⁿ`.
* `Good B out` (`GoodEuc`): moreover `‖v‖₂² ≤ ‖B z'‖₂²` for all `z' ≠ 0` (ties allowed).
* `L_n = ⌈log₂(n+2)⌉`, `g_a(n) = a·(1 + ⌈n/√L_n⌉)`, `H_{a,k}(r,n,m) = ⌈2^{rn + g_a(n)}⌉·(n+m+1)^k`; powers and
  logarithms are real, then rounded up.
* The program and the constants `a, k, c` are chosen before the input; for Theorem 10.1 they may depend on `κ` and
  on the counting witness (the hypothesis `Count κ` is a `Prop`). -/

@[expose] public section

noncomputable section

namespace GDD.Spec

open CvprLinfty.Algorithm
open CvprLinfty.Layered.WordRAMSpec (WProgram wordSize LegalVector)

/-- `L_n = ⌈log₂(n+2)⌉`. -/
def Ln (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

/-- The subexponential padding `g_a(n) = a·(1 + ⌈n/√L_n⌉)`. -/
def gPad (a n : ℕ) : ℕ := a * (1 + ⌈(n : ℝ) / Real.sqrt (Ln n)⌉₊)

/-- The resource envelope `H_{a,k}(r, n, m) = ⌈2^{r n + g_a(n)}⌉ · (n + m + 1)^k`. -/
def Hbound (a k : ℕ) (r : ℝ) (n m : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ (r * n + gPad a n)⌉₊ * (n + m + 1) ^ k

/-- `Good B out`: the output decodes to a Euclidean shortest nonzero vector of `L(B)` (ties allowed). -/
def GoodEuc {n : ℕ} (B : CvprLinfty.RationalBasis n) (out : List Bool) : Prop :=
  ∃ v, CvprFasterSVP.GDD26.decodeVec n out = some v ∧ CvprFasterSVP.GDD26.IsShortest B v

/-- `EucSpec(r, s', Q)`: every execution halts within time `T = H(r)` and peak dense
bit space `S = H(s')` with a legal output, and the output is a shortest vector with probability at least `2/3`. -/
def EucSpec (r s : ℝ) (Q : WProgram) : Prop :=
  Q.OracleFree ∧ ∃ a k c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧
    ∀ (n : ℕ) (B : CvprLinfty.RationalBasis n), ValidInput B →
      let m := inputSize B
      let w := wordSize c n m
      let T := Hbound a k r n m
      let S := Hbound a k s n m
      EveryChargedExecution w Q (encodeBasis B) T T S (LegalVector B) ∧
        (2 / 3 : ENNReal) ≤ chargedOutputProb w Q (encodeBasis B) T (GoodEuc B)

/-- Theorem 10.1 (`thm:svp-uniform`): under the bounded-radius count `Count κ` for a rational
`log₂(4/3)/2 < κ < 1/2`, SVP has time exponent `K₀(κ)` and space exponent `α₀(κ)`. -/
def SVPUniformStatement : Prop :=
  ∀ κ : ℚ, Real.logb 2 (4 / 3) / 2 < (κ : ℝ) → (κ : ℝ) < 1 / 2 → GDD.Lattice.Count κ →
    ∃ Q, EucSpec (GDD.Numeric.K0 κ) (GDD.Numeric.alpha0 κ) Q

/-- The SVP time exponent `\svptime = K₀(401/1000) = −½·log₂(1 − 2^{−599/500})` (`eq:svp-kl-exponents`). -/
def svpTime : ℝ := -(Real.logb 2 (1 - (2 : ℝ) ^ (-(599 : ℝ) / 500))) / 2

/-- The SVP bit-space exponent `\svpspace = α₀(401/1000) = ½·log₂(1 + 2^{−599/500})`. -/
def svpSpace : ℝ := Real.logb 2 (1 + (2 : ℝ) ^ (-(599 : ℝ) / 500)) / 2

/-- Theorem 1.3 (`thm:svp-main`): the KL instance `κ = 401/1000`, i.e. `x = 2^{-599/500}`. -/
def SVPMainStatement : Prop :=
  ∃ Q, EucSpec svpTime svpSpace Q

end GDD.Spec
