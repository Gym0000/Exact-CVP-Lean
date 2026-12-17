import ExactCVP.ReleaseIndexedLeaf
import ExactCVP.ReleaseChartBasis
import ExactCVP.ReleaseLeafWidth

/-! # Returning a projected draw in the actual integer coordinates of a sheared leaf -/
namespace CVPRelease.ShearedLeaf
open CVP CVP.IntegerAveraging CVP.RankGap CVP.ParityMass CVP.FlagBasis CVP.BinaryFiber
open GPVChart ShortRank ChartBasis GDD.Prob InnerProductSpace
open scoped InnerProductSpace Classical

variable {d m k N J a n w : ℕ}

/-- Concatenate prefix and suffix, scale the prescribed coordinates, and
apply the common integer shear. The code needs no real-valued witness. -/
def reconstruct (M : Maps (15*d) m) (J : ℕ) (suffix : Fin N → Vec (15*d+m-k))
    (i : Fin N) (z : Vec k) : Vec (15*d+m) :=
  Shear.applyT M J (concat (15*d+m) z (suffix i))

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P L K : AddSubgroup E} {S : Submodule ℝ E} {s : ℝ}

/-- Transport the ordered chart across equality of the actual subgroups,
without adjusting the sampler, the coordinate order, or any real weights. -/
theorem transfer [DiscreteTopology P] [DiscreteTopology L]
    {r : ℕ} (W : AddSubgroup L) (b : L ≃+ Vec r) (t : E) (eq : K = W.map L.subtype)
    (chart : Chart.Data K P S k)
    (hs : 0 < s) (hspan : Submodule.span ℝ (slice K S : Set E) = S)
    (hfin : Module.finrank ℝ S = k) (hn : 4 ≤ n) (hr : Discrete.rank P ≤ n) (hd : k ≤ n)
    (hwide : prefixMax chart * (n:ℝ)^2 ≤ s)
    {f : Fin N → P} {v : Fin N → ℚ} {Q : ℚ}
    (hN : 0 < N) (ha : N ≤ 2^a)
    (he : Suffix.Enumerates f (Projected.A P (-Sᗮ.starProjection t) s ((n:ℝ)^3)))
    (score : ∀ i, (v i:ℝ) = ‖-Sᗮ.starProjection t + (f i:E)‖^2)
    (sq : (Q:ℝ) = s^2) (fallback : Fin N)
    {width : Fin k → ℚ} (sizes : ∀ i, ScalarBounds.ratBits (width i) ≤ w)
    (widths : ∀ i, (width i:ℝ) = prefixWidth chart s i ^ 2)
    (center : Fin N → Fin k → Reverse.State k → ℚ)
    (centers : ∀ i j z, (center i j z:ℝ) = prefixCenter chart t (f i) j z)
    (output : Fin N → Reverse.State k → Vec r)
    (compute : ∀ i z, (b.symm (output i z):E) = (chart.split (f i,z):E)) :
    let tab := Suffix.build v hN Q (a+n^3+3)
    let sample := IndexedLeaf.program tab fallback w (n^3) width center output
    tvDist (Normal.mark W b t hs)
      ((Poisson.uniform (Scalar.Tape (Leaf.bits tab k w (n^3)))).map sample) ≤ Accuracy.error n := by
  subst K
  apply IndexedLeaf.accuracy W b t chart hs hspan hfin hn hr hd hwide hN ha he score sq
    fallback sizes widths center centers output
  intro i z
  apply b.symm.injective
  apply Subtype.ext
  rw [Chart.lift, Normal.decode_coeff]
  exact compute i z

variable (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E)
    (hB : Function.Injective B) (hk : k ≤ 15*d+m)
    (M : Maps (15*d) m) (J : ℕ) (cut : 15*d ≤ k)

omit [FiniteDimensional ℝ E] in
theorem span :
    Submodule.span ℝ (slice (Shear.latticeGroup (transform B (Shear.T M J))) (flag B k) : Set E) =
      flag B k := by
  rw [← Shear.flag_transform B M J k]
  exact span_slice_flag _ _ (Shear.coe_latticeGroup _) _

theorem width_bound (hs : 0 < s) (hn : 4 ≤ n)
    (wide : ∀ i : Fin (15*d+m), i.val < k →
      ‖gramSchmidt ℝ (column (transform B (Shear.T M J))) i‖ ≤ s/(n:ℝ)^2) :
    prefixMax (shearedData B hB hk M J cut) * (n:ℝ)^2 ≤ s := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp
  apply prefixMax_le _ (by positivity)
  intro i
  have f : prefixVector (shearedData B hB hk M J cut) =
      column (transform B (Shear.T M J)) ∘ Fin.castLE hk :=
    funext (sheared_directions_single B hB hk M J cut)
  rw [f, gramSchmidt_prefix]
  exact wide _ i.isLt

theorem reconstruct_eq {L : AddSubgroup E} (b : L ≃+ Vec (15*d+m))
    (decode : ∀ z, (b.symm z:E) = Shear.evalInt B z)
    (suffix : Fin N → Vec (15*d+m-k)) (i : Fin N) (z : Vec k) :
    (b.symm (reconstruct M J suffix i z):E) =
      ((shearedData B hB hk M J cut).split (suffixEquiv B hB hk (suffix i), z):E) := by
  rw [decode, sheared_split_suffixEquiv]
  rfl

end
end CVPRelease.ShearedLeaf
