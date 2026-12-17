module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.ByContra

/-! # Uniform images and collision counts for random binary matrices

The counting argument compares entire fibers, with all entries free.
It uses no rank hypothesis on the sampled map.
-/

@[expose] public section
namespace CVP.BinaryFiber

open Finset

abbrev Bit := ZMod 2

-- A nonzero coordinate of x gives a right inverse to A ↦ A.mulVec x.
private theorem exists_mulVec_section {r n : ℕ}
    (x : Fin n → Bit) (hx : x ≠ 0) :
    ∃ L : (Fin r → Bit) → Matrix (Fin r) (Fin n) Bit,
      ∀ z, (L z).mulVec x = z := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra! h
    apply hx
    funext j
    exact h j
  refine ⟨fun z => Matrix.of (fun i j =>
    if j = k then z i * (x k)⁻¹ else 0), ?_⟩
  intro z
  funext i
  simp [Matrix.mulVec, dotProduct, ite_mul, mul_assoc, hk]

-- Translate the fiber over y to the fiber over z by subtracting L y
-- and adding L z. Recording z gives an equivalence with all matrices.
private def mulVec_fiber_equiv {r n : ℕ}
    (x : Fin n → Bit) (y : Fin r → Bit)
    (L : (Fin r → Bit) → Matrix (Fin r) (Fin n) Bit)
    (hL : ∀ z, (L z).mulVec x = z) :
    ({A : Matrix (Fin r) (Fin n) Bit // A.mulVec x = y} ×
      (Fin r → Bit)) ≃ Matrix (Fin r) (Fin n) Bit where
  toFun p := p.1.val - L y + L p.2
  invFun A :=
    (⟨A - L (A.mulVec x) + L y, by
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, hL, hL,
        sub_self, zero_add]⟩, A.mulVec x)
  left_inv := by
    rintro ⟨⟨A, hA⟩, z⟩
    have hz : (A - L y + L z).mulVec x = z := by
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, hA, hL, hL,
        sub_self, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change A - L y + L z - L ((A - L y + L z).mulVec x) + L y = A
      rw [hz, add_sub_cancel_right, sub_add_cancel]
    · exact hz
  right_inv := by
    intro A
    change A - L (A.mulVec x) + L y - L y + L (A.mulVec x) = A
    rw [add_sub_cancel_right, sub_add_cancel]

-- Thus the cardinality of one fiber times the number of targets
-- is the cardinality of the entire matrix space, including when r = 0.
theorem uniform_count {r n : ℕ} (x : Fin n → Bit) (hx : x ≠ 0)
    (y : Fin r → Bit) :
    (Finset.univ.filter (fun A : Matrix (Fin r) (Fin n) Bit =>
      A.mulVec x = y)).card * 2^r =
    Fintype.card (Matrix (Fin r) (Fin n) Bit) := by
  obtain ⟨L, hL⟩ := exists_mulVec_section (r := r) x hx
  have h := Fintype.card_congr (mulVec_fiber_equiv x y L hL)
  have hc : Fintype.card (Fin r → Bit) = 2^r := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [Fintype.card_prod, Fintype.card_subtype, hc] at h
  exact h

-- Two distinct inputs collide exactly when their nonzero difference
-- is sent to zero. Hence the collision probability is 1 / 2^r.
theorem collision_count {r n : ℕ} (x x' : Fin n → Bit)
    (hxx' : x ≠ x') :
    (Finset.univ.filter (fun A : Matrix (Fin r) (Fin n) Bit =>
      A.mulVec x = A.mulVec x')).card * 2^r =
    Fintype.card (Matrix (Fin r) (Fin n) Bit) := by
  have hx : x - x' ≠ 0 := sub_ne_zero.mpr hxx'
  simpa only [Matrix.mulVec_sub, sub_eq_zero] using
    (uniform_count (x - x') hx (0 : Fin r → Bit))

end CVP.BinaryFiber
