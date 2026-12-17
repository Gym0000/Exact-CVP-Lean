import ExactCVP.ReleaseRouted
import ExactCVP.ReleaseGridGeometry
import ExactCVP.ReleaseDepthArithmetic
import ExactCVP.TransferProbe

/-!
# A hit for the actual length-capped integer-list algorithm

The finite sampler is compared only at one leaf. All rates, reference
functions, internal key estimates and path comparisons are eliminated.
-/
noncomputable section
namespace CVPRelease.TreeHit
open CVP CVP.BinaryFiber CVP.CircleKeys CVP.IntegerAveraging CVP.RankGap CVP.ParityMass
open CVP.PairStream CVP.TreeInduction CVP.OnlinePairing CVPRelease.Reference GDD.Prob
open scoped ENNReal NNReal Classical

variable {d m n k N w a₀ : ℕ} {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    {s ε : ℝ} (t : E) (v : L)

theorem rate_le {r : ℝ} (hN : 0 < N) (hε : ε ≤ 1)
    (bound : (N:ℝ) * r ≤ (1+ε) * (2:ℝ) ^ n / (2:ℝ)^d) :
    r ≤ (2:ℝ)^(n-d+1) / N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hn, mul_comm r]
  refine bound.trans ?_
  rw [div_le_iff₀ (by positivity), ← pow_add]
  calc
    _ ≤ 2 * (2:ℝ)^n := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2:ℝ)^(n+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

def leaf (hs : 0 < s) (J : ℕ) :=
  Normal.mark (level e M J) b t (Slack.r_pos hs J)

/-- The law here uses a finite bit function for the payload and the original
finite routing tags. `v` appears only in the event, never in the sampler. -/
def hit [NeZero N] (s : ℝ) (k a₀ w : ℕ) {B : ℕ} (sample : (Fin B → Bool) → Vec n) : ℝ :=
  eventProb (Poisson.iid (Poisson.routed N ((Poisson.uniform (Fin B → Bool)).map sample) k)
    (2^(n-d+4*w))) {xs | ∃ z ∈ capped (CircleTree.rules e M b order)
      (2^(n-d+4*w)) (2^(a₀+19*d+4*w)) xs, good b v s d z}

theorem finite [NeZero N] (hk : 3 ≤ k) (hN : N = 4^(k+1))
    (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hs : 0 < s)
    (hg : ((2:ℝ)^d)^16 ≤ mass (L:Set E) s / mass (L:Set E) (s/2))
    (flat : Slack.TreeBounds L e M (k+1) s ε)
    (output : ratio L (-t) s ≤ (2:ℝ)^a₀)
    {u : ℝ} (ul : 1/(2:ℝ)^w ≤ u) (uh : u ≤ 1)
    (budget : u ≤ ((2:ℝ)^d)^19 / (N * mass (L:Set E) s) *
      Neighborhood.targetMass L (-t) v s d)
    {B : ℕ} (sample : (Fin B → Bool) → Vec n)
    (prec : ((2^(n-d+4*w):ℕ):ℝ) *
      tvDist (leaf e M b t hs (k+1)) ((Poisson.uniform (Fin B → Bool)).map sample) ≤ u/16) :
    u/16 ≤ hit (N:=N) e M b order v s k a₀ w sample := by
  have g : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨a, rate, model, bound⟩ := realize e M b t g hs hg flat
  rw [Grid.rank_of_coords L b] at bound
  have hε : ε ≤ 1 := by
    have he := flat.scaled 0 (Nat.zero_le _)
    norm_num at he
    linarith
  have input := Depth.rate_le hN hw (rate_le g hε bound)
  exact Routed.finite_hit (M:=N) (vectorKey e M b order) (b v) (good b v s d) rate
    (leaf e M b t hs (k+1)) _ k d a₀ w n hk hN (by omega)
    (fun _ hz => good_parity b hz) (model.middle order) (model.root order) ul uh
    (model.success order v ((by positivity : (0:ℝ) ≤ 1/2^w).trans ul) budget)
    input (model.total order (by omega) output) sample rfl prec

end CVPRelease.TreeHit
