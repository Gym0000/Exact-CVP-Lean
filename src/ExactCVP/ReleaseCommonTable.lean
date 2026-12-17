import ExactCVP.ReleaseShearedLeaf

/-!
# A common suffix table and precision across the entire shear family
-/
namespace CVPRelease.CommonTable
open CVP CVP.IntegerAveraging CVP.RankGap CVP.ParityMass CVP.FlagBasis CVP.BinaryFiber
open GPVChart ShortRank ChartBasis GDD.Prob InnerProductSpace
open scoped InnerProductSpace Classical

variable {d m k N a n w : ℕ}

/-- At a given width, the input scores, row order, suffix coordinates
and tape length are all fixed before the binary matrix is chosen. -/
def reader (tab : Suffix.Table N) (fallback : Fin N) (w p J : ℕ)
    (suffix : Fin N → Vec (15*d+m-k))
    (width : Maps (15*d) m → Fin k → ℚ)
    (center : Maps (15*d) m → Fin N → Fin k → Reverse.State k → ℚ) :
    Front.Sampler d m (15*d+m) (Leaf.bits tab k w p) :=
  fun M => IndexedLeaf.program tab fallback w p (width M) (center M)
    (ShearedLeaf.reconstruct M J suffix)

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : AddSubgroup E} [DiscreteTopology L]
    (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E) (hB : Function.Injective B) (hk : k ≤ 15*d+m)
    (b : L ≃+ Vec (15*d+m)) (t : E) (cut : 15*d ≤ k)
    (decode : ∀ z, (b.symm z:E) = Shear.evalInt B z)
    {s : ℝ}

abbrev P (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E) (k : ℕ) :=
  projectedGroup (Shear.latticeGroup B) (flag B k)

variable [DiscreteTopology (P B k)]

include decode in
theorem all_matrices (J : ℕ) (hs : 0 < s) (hn : 4 ≤ n) (hm : 15*d+m ≤ n)
    (wide : ∀ M : Maps (15*d) m, ∀ i : Fin (15*d+m), i.val < k →
      ‖gramSchmidt ℝ (column (transform B (Shear.T M J))) i‖ ≤ s/(n:ℝ)^2)
    {v : Fin N → ℚ} {Q : ℚ}
    (hN : 0 < N) (ha : N ≤ 2^a) (suffix : Fin N → Vec (15*d+m-k))
    (he : Suffix.Enumerates (suffixEquiv B hB hk ∘ suffix)
      (Projected.A (P B k) (-(flag B k)ᗮ.starProjection t) s ((n:ℝ)^3)))
    (score : ∀ i, (v i:ℝ) =
      ‖-(flag B k)ᗮ.starProjection t + (suffixEquiv B hB hk (suffix i):E)‖^2)
    (sq : (Q:ℝ) = s^2) (fallback : Fin N)
    (width : Maps (15*d) m → Fin k → ℚ)
    (sizes : ∀ M i, ScalarBounds.ratBits (width M i) ≤ w)
    (widths : ∀ M i, (width M i:ℝ) = prefixWidth (shearedData B hB hk M J cut) s i ^ 2)
    (center : Maps (15*d) m → Fin N → Fin k → Reverse.State k → ℚ)
    (centers : ∀ M i j z, (center M i j z:ℝ) =
      prefixCenter (shearedData B hB hk M J cut) t (suffixEquiv B hB hk (suffix i)) j z) :
    let tab := Suffix.build v hN Q (a+n^3+3)
    let sample := reader tab fallback w (n^3) J suffix width center
    ∀ M, tvDist (Normal.mark (CircleKeys.level (b.trans (Shear.e d m)) M J) b t hs)
      ((Poisson.uniform (Scalar.Tape (Leaf.bits tab k w (n^3)))).map (sample M)) ≤ Accuracy.error n := by
  let _ := discrete_of_basis (Shear.latticeGroup B) B hB (Shear.coe_latticeGroup B)
  have hr : Discrete.rank (P B k) ≤ n := by
    rw [P, rank_projected_flag _ B hB (Shear.coe_latticeGroup B) hk]
    omega
  intro tab sample M
  let data := shearedData B hB hk M J cut
  have hh := ShearedLeaf.width_bound B hB hk M J cut hs hn (wide M)
  have eq := Shear.latticeGroup_eq_level_of_coords B M J L b decode
  exact ShearedLeaf.transfer _ b t eq data hs (ShearedLeaf.span B M J)
    (finrank_flag B hB hk) hn hr (hk.trans hm) hh hN ha he score sq fallback
    (sizes M) (widths M) (center M) (centers M) _
    (ShearedLeaf.reconstruct_eq B hB hk M J cut b decode suffix)

end
end CVPRelease.CommonTable
