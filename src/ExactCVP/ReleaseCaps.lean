import ExactCVP.ReleaseReference
import ExactCVP.ReleaseFour
import ExactCVP.ReleaseLoad

/-! # Actual competition bounds. The root is tested at modulus four. -/
noncomputable section
namespace CVPRelease.Reference
open CVP CVP.BinaryFiber CVP.CircleKeys CVP.IntegerAveraging CVP.RankGap CVP.ParityMass
open CVP.PairMoments CVP.TreeInduction CVP.OnlinePairing
open scoped ENNReal NNReal Classical

variable {d m n k N : ℕ} {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    {s ε : ℝ} (t : E) {a : ℕ → ℝ} {rate : ℝ≥0} {p : PMF (Vec n)}

theorem price_cap (hN : 0 < N) (flat : Slack.TreeBounds L e M (k+1) s ε)
    {j : ℕ} (hj : j ≤ k) {x : ℝ≥0∞}
    (hx : x ≤ ENNReal.ofReal ((1+ε) / (N:ℝ))) :
    Recurrence.factor (ENNReal.ofReal (1+ε)) k j * x ≤ (TreeBudget.cap N j : ℝ≥0∞) := by
  have he : 0 < 1+ε := by linarith [flat.nonneg]
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hp := (flat.propagated (k-j) (by omega)).2
  apply (mul_le_mul_right hx _).trans
  rw [Recurrence.factor, ← ENNReal.ofReal_pow he.le, ← ENNReal.ofReal_mul (by positivity),
    ← mul_div_assoc]
  apply le_trans (b := ENNReal.ofReal (2/(N:ℝ)))
  · apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (hp.trans (by norm_num)) hn.le
  · rw [← ENNReal.ofReal_coe_nnreal]
    simp only [TreeBudget.cap, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast, le_refl]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- These hypotheses speak only of the shear, the Gaussian scale and the leaf.
In particular they are not hypotheses about loads at any actual internal node. -/
structure Model (N k : ℕ) (s ε : ℝ) (a : ℕ → ℝ) (rate : ℝ≥0) (p : PMF (Vec n)) : Prop where
  groups : 0 < N
  width : 0 < s
  growth : ((2:ℝ)^d)^16 ≤ mass (L:Set E) s / mass (L:Set E) (s/2)
  pos : ∀ j, 1 ≤ j → 0 < a j
  levels : Parity.Levels L s ((2:ℝ)^d) (Slack.r s) a (k+1)
  flat : Slack.TreeBounds L e M (k+1) s ε
  leaf : ref e M b t (offset L (-t)) N s a (k+1) = fun x => (rate:ℝ≥0∞) * p x

variable {e M b t}
theorem Model.middle (h : Model e M b t N k s ε a rate p) :
    SupportedCaps (CircleTree.rules e M b order) N rate p k (TreeBudget.cap N) := by
  have upper := (local_bounds e M b order t (offset L (-t)) h.groups h.width h.pos h.levels h.flat).2
  apply upper.supportedCaps h.leaf
  intro j hj hjk z hz
  apply price_cap e M h.groups h.flat hjk
  have bound := Parity.level_cap (-t) h.width (by positivity) h.growth h.levels
    (Nat.succ_pos j) (Nat.succ_le_succ hjk) (b.symm z)
  have hn : (0:ℝ) < N := by exact_mod_cast h.groups
  have he : 0 ≤ 1+ε := by linarith [h.flat.nonneg]
  exact Load.avg_onLevel_energy_le_of_ne_zero e M b order j hj z t (Slack.r s (j+1))
    (offset L (-t)) (coeff e M N s a (j+1)) (a (j+1)) N (1+ε)
    (Slack.r_pos h.width _) (h.pos _ (Nat.succ_pos j)).le hn he
    (by rw [coeff, amplitude, ite_eq_right (Nat.succ_ne_zero _)])
    (fun y => (h.flat.key_mass j hj (Nat.lt_succ_of_le hjk) y).2) bound hz

theorem Model.root (h : Model e M b t N k s ε a rate p) (z : Vec n) :
    avg (sideMass N rate p (CircleTree.rules e M b order) k) (equalKeys (digits 4) z)
      ≤ (TreeBudget.cap N 0 : ℝ≥0∞) := by
  have upper := (local_bounds e M b order t (offset L (-t)) h.groups h.width h.pos h.levels h.flat).2
  have u := upper.test h.leaf (j:=1) (Nat.succ_pos k) (equalKeys (digits 4) z)
  apply u.trans
  change Recurrence.factor _ k 0 * avg _ _ ≤ _
  apply price_cap e M h.groups h.flat (Nat.zero_le k)
  rw [child_eq, first_coeff e M h.levels, show Slack.r s 0 = s by simp [Slack.r]]
  have hn : (0:ℝ) < N := by exact_mod_cast h.groups
  have gap := (le_div_iff₀ (mass_pos (GaussianMass.finite_mass L (half_pos h.width)))).mp h.growth
  exact (Four.avg_childWeight_le e M b t h.width hn gap z).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith [h.flat.nonneg]) hn.le))

end CVPRelease.Reference
