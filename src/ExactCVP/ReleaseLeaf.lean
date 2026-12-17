import ExactCVP.ReleaseChartLaw
import ExactCVP.ReleaseSuffix
import ExactCVP.ReleaseReverse

/-!
# One finite shifted leaf, with a reusable suffix table

The second bit interval is independent of the table draw. The centers
may depend on that draw and on every already chosen prefix coordinate.
The payload encoding and coordinate arithmetic are explicit inputs.
-/
namespace CVPRelease.Leaf
open CVP CVP.IntegerAveraging
open CVPRelease.Scalar (Tape)
open GDD.Prob GDD.Sampling
open scoped Classical ENNReal InnerProductSpace

variable {N d n a w p : ℕ} {X Y : Type}

/-- The reservation is independent of the actual sampled suffix. -/
def bits (t : Suffix.Table N) (d w p : ℕ) :=
  Suffix.tapeBits t (p+2) + Reverse.tapeBits d w p

def program (t : Suffix.Table N) (fallback : Fin N) (f : Fin N → X)
    (w p : ℕ) (width : Fin d → ℚ) (centers : X → Fin d → Reverse.State d → ℚ)
    (assemble : X × Reverse.State d → Y) (x : Tape (bits t d w p)) : Y :=
  let first := Suffix.tapeBits t (p+2)
  let last := Reverse.tapeBits d w p
  let y := Suffix.draw t fallback f (r:=p+2) (Scalar.front first last x)
  let z := Reverse.program w p width (centers y) (Scalar.back first last x)
  assemble (y,z)

theorem uniform_eq (X : Type) [Fintype X] [Nonempty X] :
    Draw.uniform X = Suffix.uniform X := by
  apply PMF.ext
  intro z
  apply (ENNReal.toReal_eq_toReal_iff' ((Draw.uniform X).apply_ne_top z)
    ((Suffix.uniform X).apply_ne_top z)).mp
  rw [Suffix.uniform_mass, Draw.uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

theorem law (t : Suffix.Table N) (fallback : Fin N) (f : Fin N → X)
    (w p : ℕ) (width : Fin d → ℚ) (centers : X → Fin d → Reverse.State d → ℚ)
    (assemble : X × Reverse.State d → Y) :
    (Draw.uniform (Tape (bits t d w p))).map (program t fallback f w p width centers assemble) =
      LeafTV.leaf (Suffix.actual t fallback f (p+2))
        (fun y => (Draw.uniform (Tape (Reverse.tapeBits d w p))).map
          (Reverse.program w p width (centers y))) assemble := by
  have eq := Scalar.map_split (Suffix.draw t fallback f (r:=p+2))
    (id : Tape (Reverse.tapeBits d w p) → Tape (Reverse.tapeBits d w p))
    (fun y z => assemble (y,Reverse.program w p width (centers y) z))
  rw [PMF.map_id, uniform_eq (Suffix.Tape t (p+2))] at eq
  refine eq.trans ?_
  simp only [LeafTV.leaf, PMF.map_comp, Function.comp_def]
  rfl

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P L : AddSubgroup E} {S : Submodule ℝ E} [DiscreteTopology P] [DiscreteTopology L]
    (W : AddSubgroup L) (b : L ≃+ Vec n) (t : E) {s : ℝ}
    (chart : Chart.Data (W.map L.subtype) P S d)
    (R : LeafTV.ReverseLaw P (Fin d → ℤ))

theorem tv (hs : 0 < s) (matchWeight : Chart.Matches W t chart R s)
    {A : Finset P} {f : Fin N → P} {v : Fin N → ℚ} {Q : ℚ} {c τ : ℝ}
    (hN : 0 < N) (he : Suffix.Enumerates f A) (hc : 0 < c)
    (score : ∀ i, (Chart.weights P S t hs).w (f i) = c * Suffix.weight Q (v i))
    (hQ : 0 < Q) (ha : N ≤ 2^a) (hp : 1 ≤ p) (fallback : Fin N)
    (tail : (Chart.weights P S t hs).omitted A ≤ τ)
    {width : Fin d → ℚ} (positive : ∀ i, 0 < width i)
    (sizes : ∀ i, ScalarBounds.ratBits (width i) ≤ w)
    (centers : P → Fin d → Reverse.State d → ℚ)
    (hist : ∀ y ∈ A, R.draw y = reversePMF 0 d (Reverse.idealKernel width (centers y) positive)) :
    let tab := Suffix.build v hN Q (a+p+3)
    let sample := program tab fallback f w p width centers (Chart.lift W b chart)
    tvDist ((Draw.uniform (Tape (bits tab d w p))).map sample) (Normal.mark W b t hs) ≤
      R.ε + τ + 1 / 2^p + (d:ℝ)/2^p := by
  intro tab sample
  unfold sample
  rw [law]
  apply Chart.tv W b t chart R hs matchWeight
  refine Suffix.tableGuarantee hN he hc score hQ ha p fallback tail ?_
  intro y hy
  rw [hist y hy]
  exact Reverse.program_tv positive sizes hp (centers y)

end
end CVPRelease.Leaf
