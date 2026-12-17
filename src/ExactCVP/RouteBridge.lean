import CVP.TreeBudget
import CVP.CircleTree
import CVP.TreeInventory
import Mathlib.Tactic
open CVP CVP.IntegerAveraging CVP.PairMoments CVP.PairStream
open CVP.GroupMoments CVP.TreeInduction CVP.OnlinePairing
open scoped ENNReal NNReal Classical
namespace CVPRelease.Routed
variable {n M : ℕ} (key : ℕ → Vec n → Vec n) (x : Vec n)
  (good : Vec n → Prop) [DecidablePred good]
theorem rootPartners (sub : ∀ v, good v → digits 2 v = digits 2 x)
    (μ : Vec n → ℝ≥0∞) {Q : ℝ≥0∞}
    (fine : ∀ c, avg μ (equalKeys (digits 4) c) ≤ Q) :
    partners (IntegerTree.rules key) μ (tests good) Q := by
  have h (a b : Vec n) (hk : digits 2 a = digits 2 b) (hg : good (midpoint a b)) :
      digits 4 (x+x-a) = digits 4 b ∧ digits 4 (x+x-b) = digits 4 a := by
    have he := midpoint_exact a b hk
    have hm := sub _ hg
    constructor <;> funext i <;>
      have h1 := congrFun he i <;> have h2 := congrFun hm i <;>
      simp only [Pi.add_apply,Pi.sub_apply,digits,Nat.cast_ofNat] at h1 h2 ⊢ <;> omega
  constructor
  · intro a _
    apply le_trans _ (fine (x+x-a))
    apply avg_mono
    intro b
    simp only [kernel,mask,IntegerTree.rules,ite_true,tests,equalKeys]
    by_cases hk : digits 2 a = digits 2 b
    · by_cases hg : good (midpoint a b)
      · simp [hk,hg,(h a b hk hg).1]
      · simp [hk,hg]
    · simp [hk]
  · intro b _
    apply le_trans _ (fine (x+x-b))
    apply avg_mono
    intro a
    simp only [kernel,mask,IntegerTree.rules,ite_true,tests,equalKeys]
    by_cases hk : digits 2 a = digits 2 b
    · by_cases hg : good (midpoint a b)
      · simp [hk,hg,(h a b hk hg).2]
      · simp [hk,hg]
    · simp [hk]

theorem price {w : ℕ} (hw : 4 ≤ w) {u : ℝ} (ul : 1/(2:ℝ)^w ≤ u) (uh : u ≤ 1) :
    u/8 ≤ (3*u/4)/(3+3*(3*u/4)) - 2/(2:ℝ)^(3*w) := by
  have up : 0 < u := lt_of_lt_of_le (by positivity) ul
  have large : (112:ℝ) ≤ 2^(2*w) :=
    (by norm_num : (112:ℝ) ≤ 2^8).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have he : 2/(2:ℝ)^(3*w) ≤ u/56 := by
    apply le_trans _ (div_le_div_of_nonneg_right ul (by norm_num))
    rw [show 3*w = 2*w+w by omega, pow_add,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right large (by positivity : (0:ℝ) ≤ 2^w)]
  have low : u/7 ≤ (3*u/4)/(3+3*(3*u/4)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith only [he,low]

theorem routedHit [NeZero M] (r : ℝ≥0) (p : PMF (Vec n)) (k d a w m : ℕ) 
    (hk : 3 ≤ k) (hM : M = 4^(k+1)) (hw : 4 ≤ w)
    (sub : ∀ v, good v → digits 2 v = digits 2 x)
    (middle : SupportedCaps (IntegerTree.rules key) M r p k (TreeBudget.cap M))
    (root : ∀ c, avg (sideMass M r p (IntegerTree.rules key) k) 
      (equalKeys (digits 4) c) ≤ (TreeBudget.cap M 0 : ℝ≥0∞))
    {u : ℝ} (ul : 1/(2:ℝ)^w ≤ u) (uh : u ≤ 1)
    (hz : u/2 ≤ (avg (rootMass (IntegerTree.rules key) M r p k) (tests good)).toReal)
    (hlen : (2*(M:ℝ))^(k+1) * (r:ℝ) ≤ 2^(m-d+w))
    (hout : (∑' v, rootMass (IntegerTree.rules key) M r p k v).toReal ≤ 2^(a+19*d+w)) :
    u/8 ≤ ((Poisson.iid (Poisson.routed M p k) (2^(m-d+4*w))).toOuterMeasure
      {xs | ∃ v ∈ capped (IntegerTree.rules key) (2^(m-d+4*w)) (2^(a+19*d+4*w)) xs, good v}).toReal := by
  have up : 0 < u := lt_of_lt_of_le (by positivity) ul
  exact (price hw ul uh).trans (TreeBudget.padded (IntegerTree.rules key) r p k good hk hM middle
    (rootPartners key x good sub _ root) (by positivity) (by linarith only [hz]) hlen hout)

theorem routedInventory (n m d a : ℕ) : 
    2^Parameters.padding n * (2^(m-d+4*Parameters.padding n) +
     Parameters.records n a d * Parameters.moves d) =
      2^(5*Parameters.padding n)*Parameters.listWork m d a := by
  unfold Parameters.records Parameters.moves Parameters.listWork
  rw [mul_add, mul_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 2 <;> omega

end CVPRelease.Routed
