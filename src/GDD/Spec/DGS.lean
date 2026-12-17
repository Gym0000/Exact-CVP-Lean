module

public import GDD.Spec.SVP
public import GDD.Gaussian.Smoothing
public import CvprLinfty.Layered.Enumeration.Specification

/-! # Top-level specification: discrete Gaussian sampling

Specification conventions for single-sample and batch discrete Gaussian sampling:

* the total variation bound is required for `n ≥ n₀`, with `n₀` chosen with the program;
* resource bounds and output legality are required only on inputs satisfying the promise;
* the `o(n)` term in the exponents is written `a·(1 + ⌈n / k_n⌉)` with
  `k_n = max{10, ⌈log₂ log₂(n+4)⌉}` matching the endpoint schedule.

Conventions.
* Input `(B, a, σ²)`: a nonsingular rational basis, a rational shift and a positive rational squared width,
  encoded as `encBasis B ++ encVec a ++ encRat σ²`; `n ≥ 1`.
* Lattice `L = B ℤⁿ`; Gaussian weight `ρ_σ(x) = exp(−π‖x‖²/σ²)` (`GDD.Gaussian.rho`); smoothing parameter
  `η_ε(L)` from the dual mass (`GDD.Gaussian.smoothingParameter`); promise `σ ≥ α·η_{1/2}(L)`.
* The target `D_{a+L,σ}` is a real-valued function on `ℚⁿ` (mass `ρ_σ(x)/ρ_σ(a+L)` on the coset, zero elsewhere);
  total variation is compared through `TVLe`, which also demands summability so that it cannot hold vacuously.
* Time exponent `log₂(3/2)/2` (`GDD.Numeric.kStar`), bit-space exponent `log₂(4/3)/2` (`GDD.Numeric.pStar`).
  In the batch theorem the bit space includes the output. -/

@[expose] public section

noncomputable section

namespace GDD.Spec

open CvprLinfty.Algorithm CvprFasterSVP.GDD26
open CvprLinfty.Layered.WordRAMSpec (WProgram wordSize)
open CvprFasterSVP.GDD26.WordRAM (readOutput)

/-! ## Gaussians on rational cosets -/

/-- The Euclidean point of a rational vector. -/
def toE {n : ℕ} (v : Fin n → ℚ) : GDD.Lattice.E n := WithLp.toLp 2 (fun i => (v i : ℝ))

/-- The coset `a + L(B)` inside `ℚⁿ`. -/
def coset {n : ℕ} (B : CvprLinfty.RationalBasis n) (a : Fin n → ℚ) : Set (Fin n → ℚ) :=
  {x | x - a ∈ CvprLinfty.lattice B}

/-- The total Gaussian mass `ρ_σ(a + L)`, summed over integer coordinates. -/
def cosetMass {n : ℕ} (B : CvprLinfty.RationalBasis n) (a : Fin n → ℚ) (σ : ℝ) : ℝ :=
  ∑' z : Fin n → ℤ, GDD.Gaussian.rho σ (toE (a + B.mulVec fun i => (z i : ℚ)))

/-- The discrete Gaussian `D_{a+L,σ}` as a function on `ℚⁿ`. -/
def gaussProb {n : ℕ} (B : CvprLinfty.RationalBasis n) (a : Fin n → ℚ) (σ : ℝ)
    (x : Fin n → ℚ) : ℝ :=
  open Classical in
  if x ∈ coset B a then GDD.Gaussian.rho σ (toE x) / cosetMass B a σ else 0

/-- Extend a target to decoded outputs: an undecodable output (`none`) has target mass zero. -/
def optProb {α : Type*} (D : α → ℝ) : Option α → ℝ
  | some x => D x
  | none => 0

/-- `TV(μ, D) ≤ ε`, with the summability that makes the total variation meaningful. -/
def TVLe {α : Type*} (μ : PMF α) (D : α → ℝ) (ε : ℝ) : Prop :=
  Summable (fun x => |(μ x).toReal - D x|) ∧ (1 / 2) * ∑' x, |(μ x).toReal - D x| ≤ ε

/-! ## Inputs, promise and resources -/

/-- An input `(B, a, σ²)` of the DGS problems. -/
structure DGSInput (n : ℕ) where
  B : CvprLinfty.RationalBasis n
  a : Fin n → ℚ
  σsq : ℚ

namespace DGSInput

variable {n : ℕ} (I : DGSInput n)

/-- The binary encoding of the input. -/
def encode : List Bool := encBasis I.B ++ encVec I.a ++ encRat I.σsq

/-- The binary input length. -/
def size : ℕ := I.encode.length

/-- Well-formed inputs: `n ≥ 1`, `B` nonsingular, `σ² > 0`. -/
def Valid : Prop := 1 ≤ n ∧ I.B.det ≠ 0 ∧ 0 < I.σsq

/-- The width `σ = √σ²`. -/
def σ : ℝ := Real.sqrt I.σsq

end DGSInput

/-- The promise `σ ≥ α · η_{1/2}(L)`. -/
def Promise {n : ℕ} (α : ℝ) (I : DGSInput n) : Prop :=
  ∃ h : I.B.det ≠ 0,
    α * GDD.Gaussian.smoothingParameter (GDD.Lattice.Basis.ofRat I.B h).points (1 / 2) ≤ I.σ

/-- The endpoint-schedule parameter `k_n = max{10, ⌈log₂ log₂(n+4)⌉}` (`lem:endpoint-schedule`). -/
def kEnd (n : ℕ) : ℕ := max 10 ⌈Real.logb 2 (Real.logb 2 ((n : ℝ) + 4))⌉₊

/-- The DGS resource envelope `⌈2^{r n + a(1 + ⌈n / k_n⌉)}⌉ · (n + m + 1)^k`. -/
def HboundE (a k : ℕ) (r : ℝ) (n m : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ (r * n + a * (1 + ⌈(n : ℝ) / kEnd n⌉₊))⌉₊ * (n + m + 1) ^ k

/-! ## Theorem 1.1: one sample -/

/-- Output legality: the output decodes to a point of `a + L`. -/
def LegalCoset {n : ℕ} (I : DGSInput n) (out : List Bool) : Prop :=
  ∃ v, decodeVec n out = some v ∧ v ∈ coset I.B I.a

/-- The law of the decoded output after `fuel` steps; an unhalted state counts as an undecodable output. -/
def decodedLaw (n w : ℕ) (Q : WProgram) (x : List Bool) (fuel : ℕ) : PMF (Option (Fin n → ℚ)) :=
  (chargedExec w Q x fuel).map fun t => if t.halted then decodeVec n (readOutput t.mem) else none

/-- Theorem 1.1 for fixed `α > 1`, `ξ > 0`: on promise inputs every execution halts within the time and space
envelopes with an output in `a + L`, and for `n ≥ n₀` the output law is within
`exp(−c₀ n / log₂(n+2)^{2+ξ})` of `D_{a+L,σ}` in total variation. -/
def SingleDGSSpec (α ξ : ℝ) (Q : WProgram) : Prop :=
  Q.OracleFree ∧ ∃ (a k c n₀ : ℕ) (c₀ : ℝ), 1 ≤ a ∧ 1 ≤ c ∧ 0 < c₀ ∧
    ∀ (n : ℕ) (I : DGSInput n), I.Valid → Promise α I →
      let m := I.size
      let w := wordSize c n m
      let T := HboundE a k GDD.Numeric.kStar n m
      let S := HboundE a k GDD.Numeric.pStar n m
      EveryChargedExecution w Q I.encode T T S (LegalCoset I) ∧
        (n₀ ≤ n → TVLe (decodedLaw n w Q I.encode T) (optProb (gaussProb I.B I.a I.σ))
          (Real.exp (-(c₀ * n / Real.logb 2 (n + 2) ^ (2 + ξ)))))

/-- Theorem 1.1 (`thm:single-main`). -/
def SingleDGSStatement : Prop :=
  ∀ α ξ : ℝ, 1 < α → 0 < ξ → ∃ Q, SingleDGSSpec α ξ Q

/-! ## Theorem 1.2: batches -/

/-- `B_n(m, d) = max {k ≥ 0 : k^d ≤ 2^{mn}}`. -/
def Bn (m d n : ℕ) : ℕ := Nat.findGreatest (fun k => k ^ d ≤ 2 ^ (m * n)) (2 ^ (m * n))

/-- `B_full(n) = max {k ≥ 0 : 3ⁿ k² ≤ 4ⁿ}`. -/
def Bfull (n : ℕ) : ℕ := Nat.findGreatest (fun k => 3 ^ n * k ^ 2 ≤ 4 ^ n) (2 ^ n)

/-- Output legality: the output decodes to a list of exactly `len` points of `a + L`. -/
def LegalBatch {n : ℕ} (I : DGSInput n) (len : ℕ) (out : List Bool) : Prop :=
  ∃ vs, CvprLinfty.Layered.Enumeration.decodeVectorList n out = some vs ∧ vs.length = len ∧
    ∀ v ∈ vs, v ∈ coset I.B I.a

/-- The product target `D^{⊗ len}` on lists. -/
def listProb {n : ℕ} (D : (Fin n → ℚ) → ℝ) (len : ℕ) (vs : List (Fin n → ℚ)) : ℝ :=
  if vs.length = len then (vs.map D).prod else 0

/-- The law of the decoded output list after `fuel` steps; an unhalted state counts as undecodable. -/
def decodedListLaw (n w : ℕ) (Q : WProgram) (x : List Bool) (fuel : ℕ) :
    PMF (Option (List (Fin n → ℚ))) :=
  (chargedExec w Q x fuel).map fun t =>
    if t.halted then CvprLinfty.Layered.Enumeration.decodeVectorList n (readOutput t.mem) else none

/-- Theorem 1.2 for a promise `α` and output length `len n`: total variation
`exp(−c₀ n / log₂(n+2)²)` to `D_{a+L,σ}^{⊗ len n}` for `n ≥ n₀`; the space envelope includes the output. -/
def BatchSpec (α : ℝ) (len : ℕ → ℕ) (Q : WProgram) : Prop :=
  Q.OracleFree ∧ ∃ (a k c n₀ : ℕ) (c₀ : ℝ), 1 ≤ a ∧ 1 ≤ c ∧ 0 < c₀ ∧
    ∀ (n : ℕ) (I : DGSInput n), I.Valid → Promise α I →
      let m := I.size
      let w := wordSize c n m
      let T := HboundE a k GDD.Numeric.kStar n m
      let S := HboundE a k GDD.Numeric.pStar n m
      EveryChargedExecution w Q I.encode T T S (LegalBatch I (len n)) ∧
        (n₀ ≤ n → TVLe (decodedListLaw n w Q I.encode T)
          (optProb (listProb (gaussProb I.B I.a I.σ) (len n)))
          (Real.exp (-(c₀ * n / Real.logb 2 (n + 2) ^ 2))))

/-- Theorem 1.2 (`thm:batch-main`): batches of `B_n(m, d)` samples for rational `0 < m/d < min(P_*, J(α⁻²))`,
and full batches `B_full(n)` under the promise `α = 3/2` (hence for every `α ≥ 3/2`). -/
def BatchStatement : Prop :=
  (∀ α : ℝ, 1 < α → ∀ m d : ℕ, 0 < m → 0 < d →
      ((m : ℝ) / d) < min GDD.Numeric.pStar (GDD.Numeric.J (α ^ (-2 : ℝ))) →
      ∃ Q, BatchSpec α (Bn m d) Q) ∧
    ∃ Q, BatchSpec (3 / 2) Bfull Q

end GDD.Spec
