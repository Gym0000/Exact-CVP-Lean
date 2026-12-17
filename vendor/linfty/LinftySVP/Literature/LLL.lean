module

public import LinftySVP.Algorithm.Specification
public import FastersvpLean.GDD26.A4MathCompletion
public import FastersvpLean.GDD26.A4MathGS

@[expose] public section


/-!
# L1: the LLL guarantee for rectangular rational bases

LLL82 (Mathematische Annalen 261, 515--534) is the standard source.
`LLLGuarantee` is its weakened adjacent-GS consequence at parameter 3/4, together
with size reduction. This file only defines the property. The reduction `lll` of
`LinftySVP/Layered/Proofs/C5/` achieves it, as `lll_guarantee` in
`LinftySVP/Layered/Proofs/C5/Cost.lean` shows.
-/

noncomputable section

namespace LinftySVP.Literature

open FasterSVP.GDD26
open LinftySVP.Algorithm

/-- The two LLL consequences used in Appendix A: size reduction and an adjacent
bound on squared GS lengths. This is weaker than the full Lovász condition. -/
def LLLGuarantee {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) : Prop :=
  SizeReduced A ∧ ∀ i j : Fin d, j.val = i.val + 1 → ‖gs A i‖ ^ 2 ≤ 2 * ‖gs A j‖ ^ 2

end LinftySVP.Literature
