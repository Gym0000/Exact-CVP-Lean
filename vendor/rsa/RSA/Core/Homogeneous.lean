module

public import RSA.Core.GraphRing
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # The rectangle coordinates `z = s/t`, `y` without localization (Sections 3.4 and 6)

With `s = e x`, `t = f̄ = A x + u` and `z = s / t`, the paper works in the localization of the
rational graph ring at `t`. Everything used there can be stated in `𝒢_ℤ = ℤ[x, y]` itself by clearing
the powers of `t`:

* `rectLift e a m Q = t^m Q(s/t, y)`, i.e. the `ℤ`-linear map `z^b y^c ↦ s^b t^{m-b} y^c` on `ℤ[z, y]`.
  On polynomials of `z`-degree at most `m` it is the inverse of `Φ_m(P) = P / t^m` (Section 6).
  The canonical shape (eq. (canonical-shape)) is `rectLift m (C_m(z) y + D_m(z))`, and the homogeneous
  lift `χ̃(s, t) = t^s χ(s/t)` of §3.4 is `rectLift s χ`;
* `ellPoly e a = ℓ = e − A z − z y` (§6), whose image under `rectLift 1` is `e t − A s − s y = e`
  (`graph_ell_identity`, eq. (localized-graph-derivation) multiplied out).

Variable `0` of `ZYPoly = ℤ[z, y]` is `z`, variable `1` is `y`. -/

public noncomputable section

namespace RSA.Core

open MvPolynomial

/-- The coordinate ring `ℤ[z, y]` of Section 6 (variable `0` is `z`, variable `1` is `y`). -/
@[expose] abbrev ZYPoly := MvPolynomial (Fin 2) ℤ

/-- `s = e x` (§3.4). -/
@[expose] def sGraph (e : ℤ) : GraphZ := C e * graphX

/-- `ℓ = e − A z − z y` (§6), the image of `e / t` in the rectangle coordinates. -/
@[expose] def ellPoly (e a : ℤ) : ZYPoly := C e - C a * X 0 - X 0 * X 1

/-- The rectangle map `Ψ_m(Q) = t^m Q(s/t, y)`, defined on the monomial basis by
`z^b y^c ↦ s^b t^{m-b} y^c` (natural subtraction: only meaningful for `b ≤ m`, i.e. on polynomials
with `degreeOf 0 Q ≤ m`). -/
@[expose] def rectLift (e a : ℤ) (m : ℕ) : ZYPoly →ₗ[ℤ] GraphZ :=
  (basisMonomials (Fin 2) ℤ).constr ℤ fun d => sGraph e ^ d 0 * fbar a ^ (m - d 0) * graphY ^ d 1

theorem rectLift_monomial (e a : ℤ) (m : ℕ) (d : Fin 2 →₀ ℕ) (c : ℤ) :
    rectLift e a m (monomial d c) =
      C c * (sGraph e ^ d 0 * fbar a ^ (m - d 0) * graphY ^ d 1) := by
  have h : monomial d c = c • (basisMonomials (Fin 2) ℤ) d := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, rectLift, Module.Basis.constr_basis, smul_eq_C_mul]

/-- Eq. (localized-graph-derivation) with the denominator cleared: `e t − A s − s y = e`. -/
theorem graph_ell_identity (e a : ℤ) :
    C e * fbar a - C a * sGraph e - sGraph e * graphY = (C e : GraphZ) := by
  simp only [fbar, sGraph, graphU]
  ring

end RSA.Core
