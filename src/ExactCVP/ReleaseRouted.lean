import ExactCVP.ReleaseRoot
import ExactCVP.ReleaseNormal

/-!
# From a good chain to a hit in the length-capped integer tree

The auxiliary Poisson rate and the entire amplitude sequence are constructed
within the proof. Neither occurs in the finite experiment.
-/
noncomputable section
namespace CVPRelease.Reference
open CVP CVP.BinaryFiber CVP.CircleKeys CVP.IntegerAveraging CVP.RankGap CVP.ParityMass
open CVP.PairMoments CVP.PairStream CVP.TreeInduction CVP.OnlinePairing
open scoped ENNReal NNReal Classical

variable {d m n k N w a₀ : ℕ} {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    {s ε : ℝ} (t : E) {a : ℕ → ℝ} {rate : ℝ≥0} {p : PMF (Vec n)}

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem realize (hN : 0 < N) (hs : 0 < s)
    (hg : ((2:ℝ)^d)^16 ≤ mass (L:Set E) s / mass (L:Set E) (s/2))
    (flat : Slack.TreeBounds L e M (k+1) s ε) :
    ∃ a rate, Model e M b t N k s ε a rate
      (Normal.mark (level e M (k+1)) b t (Slack.r_pos hs (k+1))) ∧
      (N:ℝ) * (rate:ℝ) ≤ (1+ε) * (2:ℝ)^(Discrete.rank L) / (2:ℝ)^d := by
  have hr : 0 < (2:ℝ)^d := by positivity
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨a, ha, lev⟩ := Parity.exists_coefficients L hs hr
  have hx : Parity.Levels L s ((2:ℝ)^d) (Slack.r s) a (k+1) := lev (k+1)
  have hA := ha (k+1) (Nat.succ_pos k)
  let rate := Normal.leafRate e M (k+1) t (Slack.r s (k+1)) (a (k+1)) N
  refine ⟨a, rate, ⟨hN, hs, hg, ha, hx, flat, ?_⟩, ?_⟩
  · funext z
    simpa only [ref, coeff, amplitude, ite_eq_right (Nat.succ_ne_zero _), rate] using
      (Normal.leafRate_mul_mark e M (k+1) b t (Slack.r_pos hs (k+1)) hA hn z).symm
  · exact Normal.leafRate_bound e M (k+1) t hs hr hg hx (Nat.succ_pos k) hA hn
      (flat.leaf_mass (-t)).2

variable {e M b t}

theorem Model.success (h : Model e M b t N k s ε a rate p) (v : L) {u : ℝ}
    (hu : 0 ≤ u)
    (budget : u ≤ ((2:ℝ)^d)^19 / (N * mass (L:Set E) s) *
      Neighborhood.targetMass L (-t) v s d) :
    u/2 ≤ (avg (rootMass (CircleTree.rules e M b order) N rate p k)
      (tests (good b v s d))).toReal := by
  have lower := (local_bounds e M b order t (offset L (-t)) h.groups h.width h.pos h.levels h.flat).1
  have hle := lower.root_success h.leaf (good b v s d)
  have he : 0 ≤ 1 - ε := by
    have he := h.flat.scaled 0 (Nat.zero_le _)
    norm_num at he
    linarith
  have fin := tests_finite (root_finite (CircleTree.rules e M b order) N rate p k) (good b v s d)
  rw [← ENNReal.ofReal_le_iff_le_toReal fin]
  refine le_trans ?_ hle
  rw [root_good e M b t h.width, ← ENNReal.ofReal_pow he, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp := (h.flat.propagated (k+1) le_rfl).1
  calc
    _ ≤ 3/4 * u := by linarith
    _ ≤ _ := mul_le_mul hp budget hu (by positivity)

theorem Model.total (h : Model e M b t N k s ε a rate p)
    (hw : 1 ≤ w) (budget : ratio L (-t) s ≤ (2:ℝ)^a₀) :
    (∑' z, rootMass (CircleTree.rules e M b order) N rate p k z).toReal ≤
      2^(a₀+19*d+w) := by
  have upper := (local_bounds e M b order t (offset L (-t)) h.groups h.width h.pos h.levels h.flat).2
  have bound := upper.root_total h.leaf
  have he : 0 ≤ 1+ε := by linarith [h.flat.nonneg]
  rw [root_total e M b t h.width, ← ENNReal.ofReal_pow he,
    ← ENNReal.ofReal_mul (by positivity)] at bound
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (bound.trans (ENNReal.ofReal_le_ofReal ?_))
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.groups
  have hr := (Discrete.parity L h.width (-t)).1
  have hratio : 0 ≤ ratio L (-t) s := by linarith
  have hp := (h.flat.propagated (k+1) le_rfl).2
  have hp' : (1+ε)^(2^(k+1)-1:ℕ) ≤ (2:ℝ)^w := by
    calc
      _ ≤ (1+ε)^(2^(k+1)-1:ℕ) * (1+ε) :=
        le_mul_of_one_le_right (by positivity) (by linarith [h.flat.nonneg])
      _ ≤ 4/3 := hp
      _ ≤ (2:ℝ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hw
  rw [pow_add (2:ℝ) (a₀+19*d) w, pow_add (2:ℝ) a₀, Nat.mul_comm 19 d, pow_mul]
  calc
    _ ≤ (2:ℝ)^w * (((2:ℝ)^d)^19 * (2:ℝ)^a₀) := by
      exact mul_le_mul hp' (mul_le_mul (div_le_self (by positivity) hn) budget
        (by linarith) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end CVPRelease.Reference
