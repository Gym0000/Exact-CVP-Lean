import ExactCVP.RouteBridge
import GDD.Prob.Product
open GDD.Prob CVP CVP.PairStream CVP.IntegerAveraging CVP.PairMoments
open CVP.GroupMoments CVP.TreeInduction CVP.OnlinePairing
open scoped Classical NNReal ENNReal

namespace CVPRelease.Routed
variable {α ι : Type*} {M : ℕ} [NeZero M]
theorem tv_tag [Fintype ι] [Nonempty ι] (p q : PMF α) : 
    tvDist (Poisson.tagged ι p) (Poisson.tagged ι q) ≤ tvDist p q :=
  tvDist_bind_le_of_support _ _ _ (fun i _ => tvDist_map_le p q (Prod.mk i))

theorem tv_route (p q : PMF α) (k : ℕ) :
    tvDist (Poisson.routed M p k) (Poisson.routed M q k) ≤ tvDist p q := by
  induction k with
  | zero =>
    rw [Poisson.routed,Poisson.routed]
    exact (tvDist_map_le _ _ _).trans (tv_tag _ _)
  | succ k ih =>
    rw [Poisson.routed,Poisson.routed]
    exact (tvDist_map_le _ _ _).trans ((tv_tag _ _).trans ih)

theorem same_iid (p : PMF α) (T : ℕ) : Poisson.iid p T = iidList p T := by
  induction T with
  | zero => rw [Poisson.iid,iidList]
  | succ T ih => rw [Poisson.iid,iidList,ih]

theorem routedLoss (p q : PMF α) (T k : ℕ) (A : Set (List (Record M α))) :
    eventProb (Poisson.iid (Poisson.routed M p k) T) A -
      eventProb (Poisson.iid (Poisson.routed M q k) T) A ≤ T * tvDist p q := by
  rw [same_iid,same_iid]
  exact (eventProb_sub_le_tvDist _ _ _).trans ((tvDist_iidList_le _ _ T).trans 
    (mul_le_mul_of_nonneg_left (tv_route p q k) (Nat.cast_nonneg _)))

variable {n : ℕ} (key : ℕ → Vec n → Vec n) (x : Vec n)
  (good : Vec n → Prop) [DecidablePred good]
theorem finite_hit (r : ℝ≥0) (p q : PMF (Vec n)) (k d a w m : ℕ)
    (hk : 3 ≤ k) (hM : M = 4^(k+1)) (hw : 4 ≤ w)
    (sub : ∀ v, good v → digits 2 v = digits 2 x)
    (middle : SupportedCaps (IntegerTree.rules key) M r p k (TreeBudget.cap M))
    (root : ∀ c, avg (sideMass M r p (IntegerTree.rules key) k)
      (equalKeys (digits 4) c) ≤ (TreeBudget.cap M 0 : ℝ≥0∞))
    {u : ℝ} (ul : 1/(2:ℝ)^w ≤ u) (uh : u ≤ 1)
    (hz : u/2 ≤ (avg (rootMass (IntegerTree.rules key) M r p k) (tests good)).toReal)
    (hlen : (2*(M:ℝ))^(k+1) * (r:ℝ) ≤ 2^(m-d+w))
    (hout : (∑' v, rootMass (IntegerTree.rules key) M r p k v).toReal ≤ 2^(a+19*d+w))
    {b : ℕ} (sample : (Fin b → Bool) → Vec n)
    (law : (Poisson.uniform (Fin b → Bool)).map sample = q)
    (prec : ((2^(m-d+4*w):ℕ):ℝ)*tvDist p q ≤ u/16) :
    u/16 ≤ eventProb (Poisson.iid (Poisson.routed M ((Poisson.uniform (Fin b → Bool)).map sample) k)
      (2^(m-d+4*w))) {xs | ∃ v ∈ capped (IntegerTree.rules key) (2^(m-d+4*w)) (2^(a+19*d+4*w)) xs, good v} := by
  rw [law]
  have h := routedHit key x good r p k d a w m hk hM hw sub middle root ul uh hz hlen hout
  have lt := (routedLoss p q (2^(m-d+4*w)) k
    {xs : List (Record M (Vec n)) | ∃ v ∈ capped (IntegerTree.rules key)
      (2^(m-d+4*w)) (2^(a+19*d+4*w)) xs, good v}).trans prec
  unfold eventProb at lt ⊢
  linarith only [h,lt]
end CVPRelease.Routed
