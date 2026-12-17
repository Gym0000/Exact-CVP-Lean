import ExactCVP.ReleaseCommonTable
import ExactCVP.ReleaseLight

/-!
# Supplying the same finite reader to the tree for all shears

The stored data contain rational widths, scores and centers, ordered
suffix coordinates and integer size parameters. There is no real point,
oracle for an unknown minimum, or table of conditionals in the reader.
-/
namespace CVPRelease.Supply
open CVP CVP.IntegerAveraging CVP.FlagBasis CVP.BinaryFiber CVP.Parameters
open ChartBasis GPVChart ShortRank GDD.Prob InnerProductSpace

variable {d m k N a n w j i : ℕ}

/-- Centers must be computed from the selected row and the running suffix.
A proof of the operation count of this function is a separate RAM obligation. -/
structure Input (d m k N : ℕ) where
  nonempty : 0 < N
  fallback : Fin N
  suffix : Fin N → Vec (15*d+m-k)
  score : Fin N → ℚ
  variance : ℚ
  widths : Maps (15*d) m → Fin k → ℚ
  center : Maps (15*d) m → Fin N → Fin k → Reverse.State k → ℚ

namespace Input
variable (I : Input d m k N)

def table (n a : ℕ) := Suffix.build I.score I.nonempty I.variance (a+(Nat.pow n 3)+3)
def bits (n a w : ℕ) := Leaf.bits (I.table n a) k w (Nat.pow n 3)

def reader (n a w J : ℕ) : Front.Sampler d m (15*d+m) (I.bits n a w) :=
  CommonTable.reader (I.table n a) I.fallback w (Nat.pow n 3) J I.suffix I.widths I.center

end Input

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : AddSubgroup E} [DiscreteTopology L]
    (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E) (hB : Function.Injective B) (hk : k ≤ 15*d+m)
    (b : L ≃+ Vec (15*d+m)) (t : E) (cut : 15*d ≤ k)
    (decode : ∀ z, (b.symm z:E) = Shear.evalInt B z)
    {s : ℝ} [DiscreteTopology (CommonTable.P B k)]

/-- Each equality is local to a rational datum or a coordinate of an actual row.
No probability statement or simulated running-time claim is an input. -/
structure Geometry (I : Input d m k N) (n a w J : ℕ) (q : ℝ) : Prop where
  count : N ≤ 2^a
  table : Suffix.Enumerates (suffixEquiv B hB hk ∘ I.suffix)
    (Projected.A (CommonTable.P B k) (-(flag B k)ᗮ.starProjection t) q ((n:ℝ)^3))
  scores : ∀ r, (I.score r:ℝ) =
    ‖-(flag B k)ᗮ.starProjection t + (suffixEquiv B hB hk (I.suffix r):E)‖^2
  variance : (I.variance:ℝ) = q^2
  sizes : ∀ M r, ScalarBounds.ratBits (I.widths M r) ≤ w
  widths : ∀ M r, (I.widths M r:ℝ) =
    prefixWidth (shearedData B hB hk M J cut) q r ^ 2
  centers : ∀ M r l z, (I.center M r l z:ℝ) =
    prefixCenter (shearedData B hB hk M J cut) t (suffixEquiv B hB hk (I.suffix r)) l z

include decode in
theorem supply (I : Input d m k N) (hn : 4 ≤ n) (hm : 15*d+m ≤ n)
    (hs : 0 < s) (hi : 1 ≤ i) (depth : j+1 = 24*ell n*i)
    (short : 15*d ≤ (gsPrefix B ((n:ℝ)*s)).val)
    (hcut : k = (gsPrefix B (Slack.r s (j+1) / ((2:ℝ)^ell n)^4)).val)
    (data : Geometry B hB hk t cut I n a w (j+1) (Slack.r s (j+1))) :
    ∀ M, tvDist (TreeHit.leaf (b.trans (Shear.e d m)) M b t hs (j+1))
      ((Poisson.uniform (Front.Bits (I.bits n a w))).map (I.reader n a w (j+1) M))
      ≤ Accuracy.error n := by
  have np : 0 < n := by omega
  have wide (M : Maps (15*d) m) (l : Fin (15*d+m)) (hl : l.val < k) :
      ‖gramSchmidt ℝ (column (transform B (Shear.T M (j+1)))) l‖ ≤
      Slack.r s (j+1)/(n:ℝ)^2 := by
    rw [depth, LeafWidth.slack_r_eq] at hcut ⊢
    exact LeafWidth.leaf_gs_le B M np (ell_pos np) (Light.two_mul_le_pow_ell n)
      hi hs short l (hl.trans_eq hcut)
  exact CommonTable.all_matrices B hB hk b t cut decode _ (Slack.r_pos hs _) hn hm wide
    I.nonempty data.count I.suffix data.table data.scores data.variance I.fallback I.widths
    data.sizes data.widths I.center data.centers

include decode in
theorem precise (I : Input d m k N) (hn : 4 ≤ n) (hm : 15*d+m ≤ n)
    (hs : 0 < s) (hi : 1 ≤ i) (depth : j+1 = 24*ell n*i)
    (short : 15*d ≤ (gsPrefix B ((n:ℝ)*s)).val)
    (hcut : k = (gsPrefix B (Slack.r s (j+1) / ((2:ℝ)^ell n)^4)).val)
    (data : Geometry B hB hk t cut I n a w (j+1) (Slack.r s (j+1)))
    (large : (Front.arrivals (15*d+m) d (padding n):ℝ) * Accuracy.error n ≤
      1/(2:ℝ)^padding n/16) :
    Front.Precise (b.trans (Shear.e d m)) b t (I.reader n a w (j+1)) hs j (padding n) := by
  intro M _
  refine (mul_le_mul_of_nonneg_left
    (supply B hB hk b t cut decode I hn hm hs hi depth short hcut data M)
    (Nat.cast_nonneg _)).trans (large.trans ?_)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ (by norm_num)

end
end CVPRelease.Supply
