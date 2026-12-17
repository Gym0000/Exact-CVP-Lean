module

public import CVP.FirstBuckets
import Mathlib.Tactic.Ring

/-!
# The moment recurrence for one middle group

The reference mass counts all matching edges. Sharing a left or a right
occurrence costs at most one partner bound each. Within one group the
retained edges have distinct endpoints, so their second factorial moment
is bounded by the product of the two reference measures.
-/

@[expose] public section
noncomputable section
namespace CVP.PairMoments
open scoped ENNReal Classical

variable {α β γ κ : Type*}

/-- Push a nonnegative mass along a deterministic map. -/
def pushMass (p : α → ℝ≥0∞) (f : α → β) (y : β) :=
  avg p (fun x => if f x = y then 1 else 0)

theorem pushMass_avg (p : α → ℝ≥0∞) (f : α → β) (g : β → ℝ≥0∞) :
    avg (pushMass p f) g = avg p (fun x => g (f x)) := by
  simp only [pushMass, avg, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x)]
  · simp
  · intro y hy
    simp [Ne.symm hy]

def meanCounts (p : PMF (List α)) (x : α) :=
  avg p (fun xs => total xs (fun a => if a = x then 1 else 0))

theorem avg_counts (p : PMF (List α)) (f : α → ℝ≥0∞) :
    avg (meanCounts p) f = avg p (fun xs => total xs f) := by
  simp only [meanCounts, avg, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun xs => ?_
  simp only [mul_assoc, ← total_mul, ENNReal.tsum_mul_left]
  congr 1
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [total_cons, tsum_add, ih]
    rw [tsum_eq_single a]
    · simp
    · intro y hy
      simp [Ne.symm hy]

theorem lift_lower (p : PMF (List α)) (μ : α → ℝ≥0∞) (a : ℝ≥0∞)
    (h : ∀ x, a * μ x ≤ meanCounts p x) (f : α → ℝ≥0∞) :
    a * avg μ f ≤ avg p (fun xs => total xs f) := by
  rw [← avg_counts, avg, avg, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  change a * (μ i * f i) ≤ meanCounts p i * f i
  rw [← mul_assoc]
  exact mul_le_mul_left (h i) _

def FiniteMass (μ : α → ℝ≥0∞) : Prop := (∑' x, μ x) ≠ ∞

variable [DecidableEq κ] (key : α → κ) (combine : α × α → β)
    {p q : PMF (List α)} {μ ν : α → ℝ≥0∞} {l r Q : ℝ≥0∞}

/-- Raw product, restricted to one key and pushed to the paired value. -/
def reference (μ ν : α → ℝ≥0∞) :=
  pushMass (fun e : α × α => μ e.1 * ν e.2 * equalKeys key e.1 e.2) combine

theorem reference_avg (μ ν : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    avg (reference key combine μ ν) g =
      tensor μ ν (mask key (fun e => g (combine e))) := by
  rw [reference, pushMass_avg, avg, tsum_prod (f := fun a b =>
    μ a * ν b * equalKeys key a b * g (combine (a,b)))]
  simp only [tensor, avg, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  by_cases h : key x = key y <;> simp [h, equalKeys, mask, mul_assoc]

theorem reference_finite (hm : FiniteMass μ) (hn : FiniteMass ν) :
    FiniteMass (reference key combine μ ν) := by
  have h := reference_avg key combine μ ν (fun _ => 1)
  have up : (∑' x, reference key combine μ ν x) ≤ (∑' x, μ x) * (∑' y, ν y) := by
    simp only [avg, mul_one] at h
    rw [h]
    refine (tensor_mono μ ν (g := fun _ _ => 1) ?_).trans_eq ?_
    · intro a b; unfold mask; split <;> simp
    · simp only [tensor, avg, mul_one, ENNReal.tsum_mul_right]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hm hn) up

def PartnerBound (μ : α → ℝ≥0∞) (Q : ℝ≥0∞) : Prop :=
  ∀ x, avg μ (equalKeys key x) ≤ Q

theorem Control.middle_loss (hp : Control p μ l) (hq : Control q ν r)
    (hμ : PartnerBound key μ Q) (hν : PartnerBound key ν Q) (f : α → α → ℝ≥0∞) :
    l * r * tensor μ ν f ≤
      tensor p q (fun xs ys => edges (firsts key xs) (firsts key ys) f) +
        (2 * Q) * tensor μ ν f := by
  let left := fun a b c => f a b * equalKeys key b c
  let right := fun a b c => f a c * equalKeys key a b
  have leftCost : avg μ (fun a => tensor ν ν (left a)) ≤ Q * tensor μ ν f := by
    simp only [left, tensor, avg_const_mul]
    rw [← avg_const_mul]
    refine avg_mono _ fun a => ?_
    rw [← avg_const_mul]
    exact avg_mono _ fun b => (mul_le_mul_right (hν b) _).trans_eq (mul_comm ..)
  have rightCost : avg ν (fun c => tensor μ μ (fun a b => right a b c)) ≤ Q * tensor μ ν f := by
    rw [tensor_swap μ ν f]
    simp only [right, tensor, avg_const_mul]
    rw [← avg_const_mul]
    refine avg_mono _ fun c => ?_
    rw [← avg_const_mul]
    exact avg_mono _ fun a => (mul_le_mul_right (hμ a) _).trans_eq (mul_comm ..)
  refine (hp.edges_lower hq f).trans ((tensor_mono p q (fun xs ys =>
    two_losses key xs ys f)).trans ?_)
  rw [tensor_add, tensor_add, add_assoc]
  refine add_le_add le_rfl ?_
  rw [mul_assoc, two_mul]
  exact add_le_add ((hp.left_upper hq left).trans leftCost)
    ((hp.right_upper hq right).trans rightCost)

/-- The statistic can be evaluated after an arbitrary interleaving if its
within-group bag is the first-pair bag for the two independent streams. -/
structure Paired (out : PMF (List β)) (p q : PMF (List α)) : Prop where
  first : ∀ g, avg out (fun zs => total zs g) =
    tensor p q (fun xs ys => total ((kept key xs ys).map combine) g)
  second : ∀ g, avg out (fun zs => off zs g) =
    tensor p q (fun xs ys => off ((kept key xs ys).map combine) g)

theorem Paired.first_eq {out : PMF (List β)} (hj : Paired key combine out p q)
    (f : β → ℝ≥0∞) :
    avg out (fun zs => total zs f) = tensor p q (fun xs ys =>
      edges (firsts key xs) (firsts key ys) (mask key (fun e => f (combine e)))) := by
  rw [hj.first]
  simp only [total_map, kept, total_matching]

theorem Control.middle {out : PMF (List β)} (hp : Control p μ l) (hq : Control q ν r)
    (hj : Paired key combine out p q) (hm : FiniteMass μ) (hn : FiniteMass ν)
    (hμ : PartnerBound key μ Q) (hν : PartnerBound key ν Q) (hQ : Q ≠ ∞)
    {lo : ℝ≥0∞} (hlo : lo + 2*Q ≤ l*r) :
    Control out (reference key combine μ ν) lo := by
  have finite := reference_finite key combine hm hn
  constructor
  · apply lift_lower
    intro b
    let test := fun x : β => if x = b then (1:ℝ≥0∞) else 0
    let f := mask key (fun e => test (combine e))
    have he : reference key combine μ ν b = tensor μ ν f := by
      rw [← reference_avg key combine μ ν test, avg, tsum_eq_single b]
      · simp [test]
      · intro x hx; simp [test, hx]
    have hfin : (2*Q) * reference key combine μ ν b ≠ ∞ := by
      have finiteAt : reference key combine μ ν b ≠ ∞ :=
        ne_top_of_le_ne_top finite (le_tsum _ b)
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hQ) finiteAt
    apply (ENNReal.add_le_add_iff_right hfin).mp
    rw [← add_mul, he]
    have he' : meanCounts out b =
        tensor p q (fun xs ys => edges (firsts key xs) (firsts key ys) f) :=
      hj.first_eq key combine test
    rw [he']
    exact (mul_le_mul_left hlo _).trans (hp.middle_loss key hq hμ hν f)
  · intro f
    rw [hj.first_eq key combine, reference_avg]
    refine (tensor_mono p q ?_).trans (hp.edges_upper hq _)
    intro xs ys
    exact (total_sublist (firsts_sub key xs) _).trans
      (total_mono xs fun _ _ => total_sublist (firsts_sub key ys) _)
  · intro g
    rw [hj.second]
    let w := fun a b c d => if key a = key b ∧ key c = key d then
      g (combine (a,b)) (combine (c,d)) else 0
    refine (tensor_mono p q (g := fun xs ys => disjointEdges xs ys w) ?_).trans
      ((hp.disjoint_upper hq w).trans_eq ?_)
    · intro xs ys
      rw [off_map]
      exact kept_second key xs ys (fun a b => g (combine a) (combine b))
    · rw [tensor, reference_avg]
      unfold four
      refine congrArg (tensor μ ν) ?_
      funext a b
      simp only [mask, reference_avg]
      by_cases hab : key a = key b
      · simp [w, hab]; rfl
      · simp [w, hab, tensor, avg]

end CVP.PairMoments
