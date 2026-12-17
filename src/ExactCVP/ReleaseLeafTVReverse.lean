import ExactCVP.ReleaseLeafTVBatch
import GDD.Sampling.Reverse

/-!
# Sequential reverse draws

The exact kernel can be specified by a product of real scalar probabilities.
For the approximate kernel the comparison works even at adaptive histories.
-/

noncomputable section

namespace CVPRelease.LeafTV

open GDD.Prob GDD.Sampling

variable {P A : Type*} {d : ℕ}

/-- Package a reverse scan when the product of its scalar atom masses is
known. The suffix condition is used only to identify that product. -/
def ReverseLaw.ofReversePMF (a₀ : A) (q : P → Fin d → (Fin d → A) → PMF A)
    (hq : ∀ p, ReadsSuffix (q p)) (f G : P → (Fin d → A) → ℝ)
    (D ε : ℝ) (hD : 0 < D) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hb : ∀ p z, D * (1 - ε) ≤ G p z ∧ G p z ≤ D * (1 + ε))
    (hm : ∀ p z, (∏ i, (q p i z (z i)).toReal) = f p z / G p z) :
    ReverseLaw P (Fin d → A) where
  draw p := reversePMF a₀ d (q p)
  f := f
  G := G
  D := D
  ε := ε
  D_pos := hD
  ε_nonneg := hε
  ε_le := hε'
  bounds := hb
  mass p z := by
    rw [reversePMF_apply _ _ _ (hq p), ENNReal.toReal_prod, hm]

/-- Accumulate per-coordinate errors using the actual reverse sampler.
Only histories over supported reference suffixes need a bound. -/
theorem TableGuarantee.of_reversePMF {W : Weights P} {R : ReverseLaw P (Fin d → A)}
    {S : Finset P} {μ : PMF P} {τ δ : ℝ}
    (a₀ : A) (q r : P → Fin d → (Fin d → A) → PMF A)
    (hdraw : ∀ p, R.draw p = reversePMF a₀ d (q p))
    (hS : 0 < ∑ p ∈ S, W.w p) (htail : W.omitted S ≤ τ)
    (hfirst : tvDist μ (W.table S hS).pmf ≤ δ) (η : Fin d → ℝ)
    (hstep : ∀ p ∈ (W.table S hS).pmf.support, ∀ i z, tvDist (r p i z) (q p i z) ≤ η i) :
    TableGuarantee W R S μ (fun p => reversePMF a₀ d (r p)) τ δ (∑ i, η i) := by
  refine ⟨hS, htail, hfirst, fun p hp => ?_⟩
  rw [hdraw p]
  exact tvDist_reversePMF_le a₀ d _ _ η (hstep p hp)

end CVPRelease.LeafTV
