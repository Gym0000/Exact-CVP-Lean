import ExactCVP.ReleaseFlagStepUpdate

/-!
# Consuming an exact reply

The only information needed about normalization is a positive integer
multiplier from the supplied first column to the reply. No property of
the algorithm that completed this column is used.
-/

namespace CVPRelease.FlagStep

open Spec CVPBase CVPBase.Distance RationalChart
open Projector (image squares)
open Tiny (Change)
open scoped Matrix

variable {m n : ℕ} {A : Basis m n} {x z : Coeff n} {g : ℤ}

theorem score_eq_dot (A : Basis m n) (x : Coeff n) :
    squared A 0 x = latticeMap A x ⬝ᵥ latticeMap A x := by
  simp only [squared, Pi.zero_apply, sub_zero, sq, latticeMap_apply, Matrix.mulVec, dotProduct]

theorem score_nonneg (A : Basis m n) (x : Coeff n) : 0 ≤ squared A 0 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem score_pos (hA : LinearIndependent ℚ A.col) (hx : x ≠ 0) :
    0 < squared A 0 x := by
  refine lt_of_le_of_ne (score_nonneg A x) ?_
  rw [ne_eq, eq_comm, score_eq_dot, dotProduct_self_eq_zero]
  exact (map_ne_zero_iff _ (latticeMap_injective_iff.mpr hA)).mpr hx

theorem score_smul (A : Basis m n) (g : ℤ) (x : Coeff n) :
    squared A 0 (g • x) = (g : ℚ) ^ 2 * squared A 0 x := by
  rw [score_eq_dot, map_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, score_eq_dot, sq, mul_assoc]

/-- Dividing out a positive common factor cannot increase the score.
For a shortest reply the scores therefore agree, even in a kernel. -/
theorem shortest_of_multiple (hz : Shortest A z) (hg : 0 < g) (he : z = g • x) :
    Shortest A x ∧ squared A 0 x = squared A 0 z := by
  have hx : x ≠ 0 := by
    intro h
    exact hz.1 (by rw [he, h, smul_zero])
  have hle : squared A 0 x ≤ squared A 0 z := by
    rw [he, score_smul]
    have h1 : (1 : ℚ) ≤ g := by exact_mod_cast (show (1 : ℤ) ≤ g by omega)
    exact le_mul_of_one_le_left (score_nonneg A x) (one_le_pow₀ h1)
  exact ⟨⟨hx, fun y hy => hle.trans (hz.2 y hy)⟩, le_antisymm hle (hz.2 x hx)⟩

/-- An actual reply on an independent query already has content one. -/
theorem shortest_multiplier_eq_one (hA : LinearIndependent ℚ A.col) (hz : Shortest A z)
    (hg : 0 < g) (he : z = g • x) : g = 1 := by
  obtain ⟨hx, eq⟩ := shortest_of_multiple hz hg he
  have hp := score_pos hA hx.1
  rw [he, score_smul] at eq
  have hsq : (g : ℚ) ^ 2 = 1 :=
    mul_right_cancel₀ hp.ne' (eq.symm.trans (one_mul _).symm)
  have hg' : 0 < (g : ℚ) := by exact_mod_cast hg
  exact_mod_cast (show (g : ℚ) = 1 by nlinarith)

variable {i : Fin n} {C : Change (n - i.val)} {v : Coeff (n - i.val)}

/-- The pivot length is computable from the query and the first column
alone. This identity also holds for a singular completion or a bad reply. -/
theorem update_score (A : Basis m n) (i : Fin n) (C : Change (n - i.val)) :
    squares (update A i C) i = squared (image A i.val) 0 (C.col (first i)) := by
  rw [Projector.squares, Exact.dot_eq, update_gs, score_eq_dot]

/-- The successful pivot is the exact projected point returned by SVP. -/
theorem update_gs_reply (hA : LinearIndependent ℚ A.col)
    (hv : Shortest (image A i.val) v) (hg : 0 < g) (he : v = g • C.col (first i)) :
    Exact.gs (update A i C) i = latticeMap (image A i.val) v := by
  have h1 := shortest_multiplier_eq_one (query_legal hA i).2 hv hg he
  rw [h1, one_smul] at he
  rw [update_gs, ← he]

theorem update_score_reply (hv : Shortest (image A i.val) v)
    (hg : 0 < g) (he : v = g • C.col (first i)) :
    squares (update A i C) i = squared (image A i.val) 0 v :=
  (update_score A i C).trans (shortest_of_multiple hv hg he).2

/-- The exact minimum transfers from the query to the changed presentation.
Here competitors are tuples in the *new* projected coordinates. -/
theorem pivot_minimal (hC : |C.det| = 1) (hv : Shortest (image A i.val) v)
    (hg : 0 < g) (he : v = g • C.col (first i))
    (y : Coeff (n - i.val)) (hy : y ≠ 0) :
    squares (update A i C) i ≤ squared (image (update A i C) i.val) 0 y := by
  have hsame := image_lattice_eq (update_lattice A i C hC)
    (update_prefixLattice A i C le_rfl)
  obtain ⟨w, hw, ew⟩ := nonzero_representative hsame hy
  rw [update_score_reply hv hg he, ← squared_eq_of_point_eq ew]
  exact hv.2 w hw

/-- Retain the earlier inequalities and add the one at this pivot. -/
theorem Partial.advance (h : Partial A i.val) (hC : |C.det| = 1)
    (hv : Shortest (image A i.val) v) (hg : 0 < g) (he : v = g • C.col (first i)) :
    Partial (FlagStep.update A i C) (i.val + 1) := by
  apply (h.update hC).succ
  intro y hy
  exact (pivot_minimal hC hv hg he y hy).trans
    (le_mul_of_one_le_left (score_nonneg _ _) (by norm_num))

/-- The successful call contract keeps the actual reply explicit and
accepts any unimodular completion of its primitive column. -/
structure Success (A : Basis m n) (i : Fin n) (C : Change (n - i.val)) : Prop where
  unimodular : |C.det| = 1
  reply : ∃ v : Coeff (n - i.val), Shortest (image A i.val) v ∧
    ∃ g : ℤ, 0 < g ∧ v = g • C.col (first i)

/-- A pointwise normalization equation with a positive natural gcd suffices. -/
theorem Success.of_nat {d : ℕ} (hC : |C.det| = 1) (hv : Shortest (image A i.val) v)
    (hd : 0 < d) (he : ∀ j, v j = (d : ℤ) * C j (first i)) :
    Success A i C := by
  refine ⟨hC, v, hv, d, by exact_mod_cast hd, ?_⟩
  funext j
  rw [Pi.smul_apply, smul_eq_mul]
  exact he j

theorem Success.advance (hs : Success A i C) (h : Partial A i.val) :
    Partial (update A i C) (i.val + 1) := by
  obtain ⟨v, hv, g, hg, he⟩ := hs.reply
  exact h.advance hs.unimodular hv hg he

end CVPRelease.FlagStep
