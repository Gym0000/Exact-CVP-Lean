module

public import RSA.Core.Root
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Basis

/-! The graph ring of §3.3. Ordinary exponents on a diagonal have the same
difference. The polynomial along each diagonal changes variable from xy to u−1. -/

public noncomputable section

namespace RSA.Core

/-- The isomorphic presentation R[x,y] of the graph. Variable 0 is x and variable 1 is y. -/
@[expose] abbrev Graph (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R
@[expose] abbrev GraphZ := Graph ℤ
@[expose] abbrev GraphQ := Graph ℚ

/-- (a−j,b) indexes x^a u^b y^j with min a j = 0. -/
@[expose] abbrev NormalMonomial := ℤ × ℕ

@[expose] def NormalMonomial.xDegree (μ : NormalMonomial) := μ.1.toNat
@[expose] def NormalMonomial.uDegree (μ : NormalMonomial) := μ.2
@[expose] def NormalMonomial.yDegree (μ : NormalMonomial) := (-μ.1).toNat

theorem NormalMonomial.normal (μ : NormalMonomial) : μ.xDegree = 0 ∨ μ.yDegree = 0 := by
  simp only [NormalMonomial.xDegree, NormalMonomial.yDegree]
  omega

variable {R : Type*} [CommRing R]

@[expose] def graphX : Graph R := MvPolynomial.X 0
@[expose] def graphY : Graph R := MvPolynomial.X 1
@[expose] def graphU : Graph R := 1 + graphX * graphY

/-- Read a trivariate expression in the paper's variable order (x,u,y). -/
@[expose] def reduceGraph : MvPolynomial (Fin 3) R →ₐ[R] Graph R :=
  MvPolynomial.aeval ![graphX, graphU, graphY]

theorem graph_relation : (graphX : Graph R) * graphY - graphU + 1 = 0 := by
  unfold graphU
  ring

@[expose] def fbar (a : R) : Graph R := MvPolynomial.C a * graphX + graphU

@[expose] def graphEval (s t : R) : Graph R →+* R := MvPolynomial.eval ![s, t]

@[simp] theorem graphEval_x (s t : R) : graphEval s t graphX = s := by
  simp [graphEval, graphX]

@[simp] theorem graphEval_y (s t : R) : graphEval s t graphY = t := by
  simp [graphEval, graphY]

@[simp] theorem graphEval_u (s t : R) : graphEval s t graphU = 1 + s * t := by
  simp [graphU]

@[simp] theorem graphEval_c (s t a : R) : graphEval s t (MvPolynomial.C a) = a := by
  simp [graphEval]

/-- Evaluation at any point satisfying the three-coordinate graph equation. -/
theorem graphEval_fbar_of_graph {a x u y : R} (h : x * y - u + 1 = 0) :
    graphEval x y (fbar a) = a * x + u := by
  simp only [fbar, map_add, map_mul, graphEval_c, graphEval_x, graphEval_u]
  linear_combination h

@[expose] def rootEval (p q e : ℕ) : GraphZ →+* ℤ :=
  graphEval (x₀ p q e : ℤ) (y₀ p q)

@[simp] theorem rootEval_u (p q e : ℕ) : rootEval p q e graphU = u₀ p q e := by
  simp [rootEval, u₀]

theorem rootEval_fbar {ε c : ℚ} {p q e : ℕ} (hv : RSA.Spec.Valid ε c p q e) :
    rootEval p q e (fbar (A (p * q) : ℤ)) = (e : ℤ) * RSA.Spec.privExp p q e := by
  simpa [rootEval, fbar, u₀] using root_fbar hv

@[expose] def normalTerm (μ : NormalMonomial) : Graph R :=
  graphX ^ μ.xDegree * graphU ^ μ.uDegree * graphY ^ μ.yDegree

/-- Reindex ordinary exponents (r,s) by the difference and the power of xy. -/
@[expose] def diagonalIndex : (Fin 2 →₀ ℕ) ≃ NormalMonomial where
  toFun d := ((d 0 : ℤ) - d 1, min (d 0) (d 1))
  invFun μ := Finsupp.single 0 (μ.xDegree + μ.2) + Finsupp.single 1 (μ.yDegree + μ.2)
  left_inv d := by
    ext i
    fin_cases i <;> simp [NormalMonomial.xDegree, NormalMonomial.yDegree]
    omega
  right_inv μ := by
    rcases μ with ⟨k, b⟩
    apply Prod.ext <;> simp [NormalMonomial.xDegree, NormalMonomial.yDegree]
    omega

/-- One polynomial in T = xy for each difference of ordinary exponents. -/
@[expose] def diagonalBlocks (R : Type*) [CommRing R] :
    Graph R ≃ₗ[R] (ℤ →₀ Polynomial R) :=
  (MvPolynomial.basisMonomials (Fin 2) R).repr ≪≫ₗ
    Finsupp.domLCongr diagonalIndex ≪≫ₗ Finsupp.curryLinearEquiv R ≪≫ₗ
    Finsupp.mapRange.linearEquiv (Polynomial.basisMonomials R).repr.symm

/-- Finitely supported graph-normal coefficients, in both directions. -/
@[expose] def nfEquiv (R : Type*) [CommRing R] : Graph R ≃ₗ[R] (NormalMonomial →₀ R) :=
  diagonalBlocks R ≪≫ₗ
    Finsupp.mapRange.linearEquiv
      ((Polynomial.taylorEquiv (-1 : R)).toLinearEquiv ≪≫ₗ (Polynomial.basisMonomials R).repr) ≪≫ₗ
    (Finsupp.curryLinearEquiv R).symm

@[expose] def nfCoeff (P : Graph R) (μ : NormalMonomial) : R := nfEquiv R P μ

@[simp] theorem nfCoeff_add (P Q : Graph R) (μ : NormalMonomial) :
    nfCoeff (P + Q) μ = nfCoeff P μ + nfCoeff Q μ := by simp [nfCoeff]

@[simp] theorem nfCoeff_smul (r : R) (P : Graph R) (μ : NormalMonomial) :
    nfCoeff (r • P) μ = r * nfCoeff P μ := by simp [nfCoeff]

theorem nfCoeff_ext {P Q : Graph R} (h : ∀ μ, nfCoeff P μ = nfCoeff Q μ) : P = Q :=
  (nfEquiv R).injective (Finsupp.ext h)

theorem nf_reconstruct (P : Graph R) : (nfEquiv R).symm (nfEquiv R P) = P :=
  (nfEquiv R).symm_apply_apply P

theorem diagonalBlocks_pow (k : ℤ) (b : ℕ) :
    diagonalBlocks R
      ((graphX : Graph R) ^ k.toNat * graphY ^ (-k).toNat * (graphX * graphY) ^ b) =
      Finsupp.single k (Polynomial.X ^ b) := by
  let i := diagonalIndex.symm (k, b)
  have h : (graphX : Graph R) ^ k.toNat * graphY ^ (-k).toNat * (graphX * graphY) ^ b =
      (MvPolynomial.basisMonomials (Fin 2) R) i := by
    rw [show (graphX : Graph R) ^ k.toNat * graphY ^ (-k).toNat * (graphX * graphY) ^ b =
      graphX ^ (k.toNat + b) * graphY ^ ((-k).toNat + b) by rw [mul_pow, pow_add, pow_add]; ring]
    simp [graphX, graphY, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      i, diagonalIndex, NormalMonomial.xDegree, NormalMonomial.yDegree]
  rw [h]
  simp only [diagonalBlocks, LinearEquiv.trans_apply, Module.Basis.repr_self,
    Finsupp.domLCongr_single, i, Equiv.apply_symm_apply]
  change Finsupp.mapRange _ (map_zero (Polynomial.basisMonomials R).repr.symm)
    ((Finsupp.single (k, b) (1 : R)).curry) = _
  rw [Finsupp.curry_single, Finsupp.mapRange_single, Module.Basis.repr_symm_single_one]
  simp [Polynomial.X_pow_eq_monomial]

theorem diagonalBlocks_aeval (k : ℤ) (p : Polynomial R) :
    diagonalBlocks R
      ((graphX : Graph R) ^ k.toNat * graphY ^ (-k).toNat * Polynomial.aeval (graphX * graphY) p)
      = Finsupp.single k p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, Finsupp.single_add]
  | monomial b r =>
    rw [Polynomial.aeval_monomial, mul_left_comm, ← Algebra.smul_def, map_smul,
      diagonalBlocks_pow, Finsupp.smul_single, Algebra.smul_def]
    congr 1
    exact Polynomial.C_mul_X_pow_eq_monomial

/-- A coordinate basis vector decodes to the actual graph monomial x^a u^b y^j. -/
@[simp] theorem nfEquiv_normalTerm (μ : NormalMonomial) :
    nfEquiv R (normalTerm μ) = Finsupp.single μ 1 := by
  rcases μ with ⟨k,b⟩
  let p : Polynomial R := (1 + Polynomial.X) ^ b
  have h : (normalTerm (k, b) : Graph R) =
      graphX ^ k.toNat * graphY ^ (-k).toNat * Polynomial.aeval (graphX * graphY) p := by
    simp [normalTerm, NormalMonomial.xDegree, NormalMonomial.uDegree, NormalMonomial.yDegree,
      p, graphU, mul_right_comm]
  rw [h]
  simp only [nfEquiv, LinearEquiv.trans_apply, diagonalBlocks_aeval, Finsupp.mapRange.linearEquiv_apply,
    Finsupp.mapRange_single]
  have ht : Polynomial.taylor (-1 : R) p = Polynomial.X ^ b := by
    simp [p, Polynomial.taylor_pow, Polynomial.taylor_X, Polynomial.taylor_one]
  change (Finsupp.curryLinearEquiv R).symm
    (Finsupp.single k ((Polynomial.basisMonomials R).repr (Polynomial.taylor (-1) p))) = _
  rw [ht, show Polynomial.X ^ b = (Polynomial.basisMonomials R) b by
    simp [Polynomial.X_pow_eq_monomial], Module.Basis.repr_self]
  exact Finsupp.uncurry_single _ _ _

@[simp] theorem nfCoeff_normalTerm (μ ν : NormalMonomial) :
    nfCoeff (normalTerm μ : Graph R) ν = if μ = ν then 1 else 0 := by
  simp [nfCoeff, Finsupp.single_apply]

@[expose] def graphToRat : GraphZ →+* GraphQ := MvPolynomial.map (Int.castRingHom ℚ)

theorem graphToRat_injective : Function.Injective graphToRat :=
  MvPolynomial.map_injective _ Int.cast_injective

@[simp] theorem graphToRat_normalTerm (μ : NormalMonomial) :
    graphToRat (normalTerm μ) = normalTerm μ := by
  simp [graphToRat, normalTerm, graphX, graphY, graphU]

theorem nfEquiv_symm_single (μ : NormalMonomial) (a : R) :
    (nfEquiv R).symm (Finsupp.single μ a) = a • normalTerm μ := by
  apply (nfEquiv R).injective
  simp [Finsupp.smul_single]

/-- Reconstruction as a finite sum of the displayed graph monomials. -/
theorem sum_nfCoeff_normalTerm (P : Graph R) :
    (nfEquiv R P).sum (fun μ a => a • normalTerm μ) = P := by
  obtain ⟨v, rfl⟩ := (nfEquiv R).symm.surjective P
  rw [LinearEquiv.apply_symm_apply]
  change Finsupp.linearCombination R normalTerm v = (nfEquiv R).symm v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single μ a => simp [nfEquiv_symm_single]

/-- The ordinary exponent vector in the independent variables (x,u,y). -/
@[expose] def formalExponent : NormalMonomial ↪ (Fin 3 →₀ ℕ) where
  toFun μ := Finsupp.single 0 μ.xDegree + Finsupp.single 1 μ.uDegree + Finsupp.single 2 μ.yDegree
  inj' := by
    rintro ⟨k,b⟩ ⟨l,c⟩ h
    have h₀ := DFunLike.congr_fun h 0
    have h₁ := DFunLike.congr_fun h 1
    have h₂ := DFunLike.congr_fun h 2
    simp [NormalMonomial.xDegree, NormalMonomial.uDegree, NormalMonomial.yDegree] at h₀ h₁ h₂
    exact Prod.ext (by omega) h₁

theorem monomial_formalExponent (μ : NormalMonomial) (c : R) :
    MvPolynomial.monomial (formalExponent μ) c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ μ.xDegree * MvPolynomial.X 1 ^ μ.uDegree *
        MvPolynomial.X 2 ^ μ.yDegree := by
  simp [formalExponent, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial]

/-- The full trivariate polynomial whose terms are in graph normal form. -/
@[expose] def normalRepresentative (P : Graph R) : MvPolynomial (Fin 3) R :=
  (nfEquiv R P).sum fun μ c => MvPolynomial.monomial (formalExponent μ) c

theorem realize_normalRepresentative (P : Graph R) : reduceGraph (normalRepresentative P) = P := by
  refine Eq.trans ?_ (sum_nfCoeff_normalTerm P)
  unfold normalRepresentative Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro μ _
  simp [reduceGraph, monomial_formalExponent, normalTerm, Algebra.smul_def, mul_assoc]

@[simp] theorem nfCoeff_graphToRat (P : GraphZ) (μ : NormalMonomial) :
    nfCoeff (graphToRat P) μ = ((nfCoeff P μ : ℤ) : ℚ) := by
  obtain ⟨v, rfl⟩ := (nfEquiv ℤ).symm.surjective P
  induction v using Finsupp.induction_linear with
  | zero => simp [nfCoeff]
  | add v w hv hw => simp only [map_add, nfCoeff_add, Int.cast_add, hv, hw]
  | single ν a =>
    rw [nfEquiv_symm_single, map_zsmul, graphToRat_normalTerm]
    rw [← Int.cast_smul_eq_zsmul ℚ]
    simp only [nfCoeff_smul, nfCoeff_normalTerm, Int.cast_mul]
    split <;> simp

end RSA.Core
