import ExactCVP.ReleaseFlagStep

/-!
# Reusing the greedy preprocessing at every rank

The exact projected minimum, together with size reduction, implies the
adjacent GS bound of the small-rank enumeration. This removes a separate
LLL implementation from the required host operations.
-/
namespace CVPRelease.Adjacent
open Spec CVPBase CVPBase.Distance RationalChart
open scoped Matrix
variable {m n : ℕ} (A : Basis m n) {i j : Fin n}

def ExactFlag : Prop :=
  ∀ a : Fin n, ∀ z : Coeff (n-a.val), z ≠ 0 →
    Projector.squares A a ≤ squared (Projector.image A a.val) 0 z

theorem residual (e : j.val = i.val + 1) :
    projectOff A i.val (A.col j) =
      rationalGS A j + gsCoeff A i j • rationalGS A i := by
  have earlier : Finset.Iio j = insert i (Finset.Iio i) := by
    ext x
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.ext_iff, Fin.lt_def]
    omega
  rw [projectOff_eq, ← gsResidual_eq_projectAway, rationalGS_eq_sub_sum A j,
    earlier, Finset.sum_insert (by simp)]
  change A.col j - (∑ k ∈ Finset.Iio i, gsCoeff A k j • rationalGS A k) = _
  abel

theorem residual_sq (e : j.val = i.val + 1) :
    let x := projectOff A i.val (A.col j)
    x ⬝ᵥ x = gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i := by
  have ne : i ≠ j := by omega
  dsimp only
  rw [residual A e]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul,rationalGS_orthogonal A ne,rationalGS_orthogonal A ne.symm,gsLengthSq]
  ring

theorem second (h : ExactFlag A) (e : j.val = i.val + 1) :
    gsLengthSq A i ≤ gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i := by
  let a : Fin (n-i.val) := ⟨1, by omega⟩
  have eq : Pick.offset i.val a = j := Fin.ext e.symm
  have nz : (Pi.single a (1 : ℤ) : Coeff (n-i.val)) ≠ 0 := by
    intro he
    simpa using congrFun he a
  have short := h i _ nz
  rw [Projector.squares_eq,FlagStep.score_eq_dot,latticeMap_single,one_smul,
    Projector.col_image,eq,residual_sq A e] at short
  exact short

theorem gap (h : ExactFlag A) (small : IsSizeReduced A) (e : j.val = i.val + 1) :
    3 * gsLengthSq A i ≤ 4 * gsLengthSq A j := by
  have a := abs_le.mp (small i j (by omega))
  have b : gsCoeff A i j ^ 2 ≤ 1/4 := by nlinarith [a.1, a.2]
  linarith only [second A h e,mul_le_mul_of_nonneg_right b (gsLengthSq_nonneg A i)]

theorem checked (h : ExactFlag A) (small : IsSizeReduced A) : CVP.SmallRank.Adjacent A := by
  intro i j e
  linarith only [gap A h small e,gsLengthSq_nonneg A j]

theorem solve (h : ExactFlag A) (small : IsSizeReduced A)
    (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) :
    let q := Tiny.Request.mk A t (1 : Tiny.Change n)
    ∃ z, q.eval = some z ∧ Nearest A t z := by
  let q := Tiny.Request.mk A t (1 : Tiny.Change n)
  have ident : q.basis = A * q.change.map (Int.castRingHom ℚ) := by
    simp [q, Matrix.map_one]
  exact (q.solution full (checked A h small) ident (by simp [q])).2.2

end CVPRelease.Adjacent
