import ExactCVP.ReleaseIntegerTableTape

/-!
# Enumerated leaves

Normalization cancels the common positive scale in the retained weights.
The finite-tape implementation uses only the two internal error allowances.
The omitted mass and the variation of fiber normalizers are separate terms
when comparing to the full law.
-/

namespace CVPRelease.IntegerTable

open CVP CVP.IntegerAveraging
open GDD.Prob GDD.Sampling
open Scalar (Tape)
open ScalarBounds (ratBits)
open IntegerReverse (State)
open scoped Classical ENNReal InnerProductSpace

variable {N d n a w p : ℕ} {X Y : Type}

section Enumeration

variable {W : LeafTV.Weights X} {R : LeafTV.ReverseLaw X (State d)}
    {A : Finset X} {f : Fin N → X} {v : Fin N → ℚ} {Q : ℚ} {c τ : ℝ}
    (hN : 0 < N) (he : Suffix.Enumerates f A) (hc : 0 < c)
    (score : ∀ i, W.w (f i) = c * Suffix.weight Q (v i))
    (hQ : 0 < Q) (ha : N ≤ 2^a)

include he hc score hQ ha

theorem tvDist_table_budget (hA : 0 < ∑ y ∈ A, W.w y) (p : ℕ) (fallback : Fin N) :
    tvDist (Suffix.actual (build v hN Q (a+p+3)) fallback f (p+2))
      (W.table A hA).pmf ≤ 1 / 2^p := by
  rw [← Suffix.target_eq_table hN he hc score hA]
  exact tvDist_actual_budget v hN Q hQ ha p fallback f

variable (hp : 1 ≤ p) (fallback : Fin N) (tail : W.omitted A ≤ τ)
    {width : Fin d → ℚ} (positive : ∀ i, 0 < width i)
    (sizes : ∀ i, ratBits (width i) ≤ w)
    (centers : X → Fin d → State d → ℚ)
    (hist : ∀ y ∈ A, R.draw y = reversePMF 0 d (Reverse.idealKernel width (centers y) positive))

include hp tail sizes hist

/-- The reverse law need only agree with the Gaussian kernel at listed suffixes.
There is no center width restriction, even for a history-dependent center. -/
theorem tableGuarantee :
    LeafTV.TableGuarantee W R A
      (Suffix.actual (build v hN Q (a+p+3)) fallback f (p+2))
      (reverseDraw w p width centers) τ (1 / 2^p) ((d : ℝ) / 2^p) := by
  refine LeafTV.TableGuarantee.of_mem (Suffix.table_pos he hc score hN) tail
    (tvDist_table_budget hN he hc score hQ ha _ p fallback) ?_
  intro y hy
  rw [hist y hy]
  exact reverse_tv positive sizes hp centers y

/-- The actual flat program compared to the full ideal law after any lift. -/
theorem leaf_tv (assemble : X × State d → Y) :
    let t := build v hN Q (a+p+3)
    tvDist ((Draw.uniform (Tape (bits t d w p))).map
      (program t fallback f w p width centers assemble)) ((R.ideal W).map assemble) ≤
        R.ε + τ + 1 / 2^p + (d : ℝ) / 2^p := by
  intro t
  rw [law]
  have h := tableGuarantee hN he hc score hQ ha hp fallback tail positive sizes centers hist
  exact h.tvDist_leaf_le assemble

end Enumeration

section Chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P L : AddSubgroup E} {S : Submodule ℝ E} [DiscreteTopology P] [DiscreteTopology L]
    (W : AddSubgroup L) (b : L ≃+ Vec n) (t : E) {s : ℝ}
    (chart : Chart.Data (W.map L.subtype) P S d)
    (R : LeafTV.ReverseLaw P (Fin d → ℤ))

/-- Specialization to the integer mark of a shifted leaf, with the same
chart, score proportionality and ideal history hypotheses as the geometric law. -/
theorem tv (hs : 0 < s) (matchWeight : Chart.Matches W t chart R s)
    {A : Finset P} {f : Fin N → P} {v : Fin N → ℚ} {Q : ℚ} {c τ : ℝ}
    (hN : 0 < N) (he : Suffix.Enumerates f A) (hc : 0 < c)
    (score : ∀ i, (Chart.weights P S t hs).w (f i) = c * Suffix.weight Q (v i))
    (hQ : 0 < Q) (ha : N ≤ 2^a) (hp : 1 ≤ p) (fallback : Fin N)
    (tail : (Chart.weights P S t hs).omitted A ≤ τ)
    {width : Fin d → ℚ} (positive : ∀ i, 0 < width i)
    (sizes : ∀ i, ratBits (width i) ≤ w)
    (centers : P → Fin d → State d → ℚ)
    (hist : ∀ y ∈ A, R.draw y = reversePMF 0 d (Reverse.idealKernel width (centers y) positive)) :
    let tab := build v hN Q (a+p+3)
    let draw := program tab fallback f w p width centers (Chart.lift W b chart)
    tvDist ((Draw.uniform (Tape (bits tab d w p))).map draw) (Normal.mark W b t hs) ≤
      R.ε + τ + 1 / 2^p + (d : ℝ) / 2^p := by
  intro tab draw
  unfold draw
  rw [law]
  exact Chart.tv W b t chart R hs matchWeight
    (tableGuarantee hN he hc score hQ ha hp fallback tail positive sizes centers hist)

end Chart

#print axioms tvDist_table_budget
#print axioms tableGuarantee
#print axioms leaf_tv
#print axioms tv

end CVPRelease.IntegerTable
