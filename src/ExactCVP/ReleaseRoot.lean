import ExactCVP.ReleaseCaps
import ExactCVP.ReleaseNeighborhood
import ExactCVP.RouteBridge

/-! # Root observation on the actual integer states -/
noncomputable section
namespace CVPRelease.Reference
open CVP CVP.BinaryFiber CVP.CircleKeys CVP.IntegerAveraging CVP.RankGap CVP.ParityMass
open CVP.PairMoments CVP.TreeInduction CVP.OnlinePairing
open scoped ENNReal NNReal Classical

variable {d m n k N w a₀ : ℕ} {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    {s ε : ℝ} (t : E) {a : ℕ → ℝ} {rate : ℝ≥0} {p : PMF (Vec n)}

def good (v : L) (s : ℝ) (d : ℕ) (z : Vec n) : Prop :=
  b.symm z ∈ Neighborhood.coefficients L v s d

theorem good_parity {v : L} {z : Vec n} (hz : good b v s d z) :
    digits 2 z = digits 2 (b v) := by
  obtain ⟨y, _, hy⟩ := (Neighborhood.mem_coefficients_iff L).mp hz
  rw [digits_eq_iff]
  refine ⟨b y, ?_⟩
  have h := congrArg b hy
  rw [map_add, map_nsmul, AddEquiv.apply_symm_apply] at h
  exact sub_eq_iff_eq_add'.mpr h.symm

theorem root_value (u : L) :
    ref e M b t (offset L (-t)) N s a 0 (b u) =
      ENNReal.ofReal ((((2:ℝ)^d)^19 / ((N:ℝ) * mass (L:Set E) s)) *
        energy (offset L (-t)) s (-t+(u:E))) := by
  simp only [ref, Fiber.onLevel, level_zero, AddSubgroup.mem_top, ite_true, Slack.r,
    pow_zero, one_mul, AddEquiv.symm_apply_apply, root_coeff, div_div, sub_eq_add_neg]
  rw [mul_comm (mass (L:Set E) s), add_comm (u:E)]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem root_good (hs : 0 < s) (v : L) :
    avg (ref e M b t (offset L (-t)) N s a 0) (tests (good b v s d)) =
      ENNReal.ofReal ((((2:ℝ)^d)^19 / ((N:ℝ) * mass (L:Set E) s)) *
        Neighborhood.targetMass L (-t) v s d) := by
  let G := Neighborhood.coefficients L v s d
  let f (u : L) := energy (offset L (-t)) s (-t+(u:E))
  let c := ((2:ℝ)^d)^19 / ((N:ℝ) * mass (L:Set E) s)
  have hc : 0 ≤ c := div_nonneg (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (mass_pos (GaussianMass.finite_mass L hs)).le)
  have hsum : Summable fun u : G => c * f u :=
    ((Discrete.converges L hs (-t) (offset L (-t))).subtype (fun z => z ∈ G)).mul_left c
  rw [avg, ← b.toEquiv.tsum_eq, Neighborhood.targetMass_eq_coefficients, ← tsum_mul_left]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg hc (energy_pos ..).le) hsum]
  rw [tsum_subtype G (fun u => ENNReal.ofReal (c * f u))]
  refine tsum_congr fun u => ?_
  change ref e M b t (offset L (-t)) N s a 0 (b u) * tests (good b v s d) (b u) = _
  rw [root_value]
  simp only [tests, good, AddEquiv.symm_apply_apply, Set.indicator, G, c, f]
  split <;> simp

theorem root_total (hs : 0 < s) :
    (∑' z, ref e M b t (offset L (-t)) N s a 0 z) =
      ENNReal.ofReal ((((2:ℝ)^d)^19 / N) * ratio L (-t) s) := by
  have hW := mass_pos (GaussianMass.finite_mass L hs)
  let c := ((2:ℝ)^d)^19 / ((N:ℝ) * mass (L:Set E) s)
  have hc : 0 ≤ c := by unfold c; positivity
  rw [← b.toEquiv.tsum_eq, ratio, normalized,
    show ((2:ℝ)^d)^19 / (N:ℝ) * (relative L (-t) (offset L (-t)) s / mass (L:Set E) s) =
      c * relative L (-t) (offset L (-t)) s by unfold c; ring,
    relative, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun u => mul_nonneg hc (energy_pos ..).le) ((Discrete.converges L hs (-t) _).mul_left c)]
  exact tsum_congr fun u => root_value e M b t u

end CVPRelease.Reference
