module

public import LinftySVP.Literature.LLL
public import FastersvpLean.GDD26.A4MathSizeReduction
public import FastersvpLean.GDD26.A4MathBounds

@[expose] public section


/-!
# Appendix A: LLLGeometry

Proof adaptation from FasterSVP commit
`d8186b6ad658de94fc5fc63c4c8027f9c1525904`, A4ProgramLLL.lean;
only its pure mathematical proofs, using the weaker
already-published LLLGuarantee, not an extra Lovasz hypothesis.
No original A4Program or unverified implementation module is imported.
These mathematical facts are not machine implementation certificates.
-/

noncomputable section
namespace LinftySVP.Preprocessing

open FasterSVP.GDD26
open InnerProductSpace

theorem lll_squared_chain {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℚ} (hA : Literature.LLLGuarantee A)
    (i j : Fin d) (hij : i ≤ j) :
    ‖gs A i‖ ^ 2 ≤ (2 : ℝ) ^ (j.val - i.val) * ‖gs A j‖ ^ 2 := by
  have hchain (t : ℕ) (hit : i.val ≤ t) (ht : t < d) :
      ‖gs A i‖ ^ 2 ≤ (2 : ℝ) ^ (t - i.val) * ‖gs A ⟨t, ht⟩‖ ^ 2 := by
    induction t, hit using Nat.le_induction with
    | base => simp
    | succ t hit ih =>
      have ht' : t < d := by omega
      calc
        ‖gs A i‖ ^ 2 ≤ (2 : ℝ) ^ (t - i.val) * ‖gs A ⟨t, ht'⟩‖ ^ 2 := ih ht'
        _ ≤ (2 : ℝ) ^ (t - i.val) * (2 * ‖gs A ⟨t + 1, ht⟩‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hA.2 _ _ rfl) (by positivity)
        _ = (2 : ℝ) ^ (t + 1 - i.val) * ‖gs A ⟨t + 1, ht⟩‖ ^ 2 := by
          rw [show t + 1 - i.val = (t - i.val) + 1 by omega, pow_succ]
          ring
  exact hchain j.val hij j.isLt

end LinftySVP.Preprocessing
