import ExactCVP.ReleaseAccuracy
import ExactCVP.ReleaseGPVChart

/-!
# A finite leaf reader with integer and rational arguments only

The complete suffix table is represented by its row indices. The reader
uses neither a projected real point nor a real-basis isometry as an input.
-/
namespace CVPRelease.IndexedLeaf
open CVP CVP.IntegerAveraging CVP.ParityMass
open CVPRelease.Scalar (Tape)
open GDD.Prob GDD.Sampling

variable {N m d n w a : ℕ}

def program (t : Suffix.Table N) (fallback : Fin N) (w p : ℕ) (width : Fin d → ℚ)
    (center : Fin N → Fin d → Reverse.State d → ℚ)
    (output : Fin N → Reverse.State d → Vec m) :
    Tape (Leaf.bits t d w p) → Vec m :=
  Leaf.program t fallback id w p width center (fun y => output y.1 y.2)

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P L : AddSubgroup E} {S : Submodule ℝ E}
    (W : AddSubgroup L) (b : L ≃+ Vec m) (t : E) {s : ℝ}
    (chart : Chart.Data (W.map L.subtype) P S d)

theorem program_eq (table : Suffix.Table N) (fallback : Fin N)
    (w p : ℕ) (width : Fin d → ℚ) {f : Fin N → P} (inj : Function.Injective f)
    (center : Fin N → Fin d → Reverse.State d → ℚ)
    (output : Fin N → Reverse.State d → Vec m)
    (compute : ∀ i z, output i z = Chart.lift W b chart (f i,z)) :
    program table fallback w p width center output =
      Leaf.program table fallback f w p width (Function.extend f center 0) (Chart.lift W b chart) := by
  funext x
  simp only [program,Leaf.program,Suffix.draw,id_eq,inj.extend_apply,compute]

theorem reverse_eq (hspan : Submodule.span ℝ (RankGap.slice (W.map L.subtype) S : Set E) = S)
    (hfin : Module.finrank ℝ S = d) (hn : 4 ≤ n) (hd : d ≤ n)
    (hwide : GPVChart.prefixMax chart * (n:ℝ)^2 ≤ s)
    {width : Fin d → ℚ} (positive : ∀ i, 0 < width i)
    (widths : ∀ i, (width i:ℝ) = GPVChart.prefixWidth chart s i ^ 2)
    (u : P) (c : Fin d → Reverse.State d → ℚ)
    (compute : ∀ i z, (c i z:ℝ) = GPVChart.prefixCenter chart t u i z) :
    (GPVChart.chartLaw chart hspan hfin t hn hd hwide).draw u =
      reversePMF 0 d (Reverse.idealKernel width c positive) := by
  rw [GPVChart.chartLaw_draw]
  apply congrArg (reversePMF 0 d)
  funext i z
  apply PMF.ext
  intro k
  have pos := GPVChart.prefixWidth_pos chart hspan hfin hn hwide i
  rw [Reverse.idealKernel, scalarPMF_apply, scalarPMF_apply, compute, widths, Real.sqrt_sq pos.le]

variable [DiscreteTopology P] [DiscreteTopology L]

/-- All analytic conditions in the reverse kernel are derived from the
actual prefix. The center identities are only needed for retained rows. -/
theorem accuracy (hs : 0 < s)
    (hspan : Submodule.span ℝ (RankGap.slice (W.map L.subtype) S : Set E) = S)
    (hfin : Module.finrank ℝ S = d) (hn : 4 ≤ n) (hr : Discrete.rank P ≤ n) (hd : d ≤ n)
    (hwide : GPVChart.prefixMax chart * (n:ℝ)^2 ≤ s)
    {f : Fin N → P} {v : Fin N → ℚ} {Q : ℚ}
    (hN : 0 < N) (ha : N ≤ 2^a)
    (he : Suffix.Enumerates f (Projected.A P (-Sᗮ.starProjection t) s ((n:ℝ)^3)))
    (score : ∀ i, (v i:ℝ) = ‖-Sᗮ.starProjection t + (f i:E)‖^2)
    (sq : (Q:ℝ) = s^2) (fallback : Fin N)
    {width : Fin d → ℚ} (sizes : ∀ i, ScalarBounds.ratBits (width i) ≤ w)
    (widths : ∀ i, (width i:ℝ) = GPVChart.prefixWidth chart s i ^ 2)
    (center : Fin N → Fin d → Reverse.State d → ℚ)
    (centers : ∀ r i z, (center r i z:ℝ) = GPVChart.prefixCenter chart t (f r) i z)
    (output : Fin N → Reverse.State d → Vec m)
    (compute : ∀ i z, output i z = Chart.lift W b chart (f i,z)) :
    let tab := Suffix.build v hN Q (a+n^3+3)
    let sample := program tab fallback w (n^3) width center output
    tvDist (Normal.mark W b t hs) ((Poisson.uniform (Tape (Leaf.bits tab d w (n^3)))).map sample) ≤
      Accuracy.error n := by
  have positive (i : Fin d) : 0 < width i := by
    have pos := GPVChart.prefixWidth_pos chart hspan hfin hn hwide i
    exact_mod_cast ((widths i).symm ▸ sq_pos_of_pos pos : (0:ℝ) < width i)
  intro tab sample
  unfold sample
  rw [program_eq W b chart tab fallback w _ width he.injective center output compute]
  apply Accuracy.cubic W b t chart (GPVChart.chartLaw chart hspan hfin t hn hd hwide) hs
    (GPVChart.chartLaw_f chart hspan hfin t hn hd hwide) hn hr hd le_rfl hN ha he score sq
    fallback positive sizes
  intro y hy
  obtain ⟨i,rfl⟩ := (he.mem_iff y).mp hy
  rw [he.injective.extend_apply]
  exact reverse_eq W t chart hspan hfin hn hd hwide positive widths _ _ (centers i)

end
end CVPRelease.IndexedLeaf
