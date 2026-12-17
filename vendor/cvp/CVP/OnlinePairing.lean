module

public import CVP.TreeInduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online pairing with fixed budgets

Depth is k+1. There are m groups per node, and every mark has the same
distribution p before routing. The positive scale r affects the proof
only. The executable finite-list rule reads at most T inputs and retains
at most B root values. No Poisson count or continuous time is sampled by
that rule. This is a probability theorem on finite records, not a bound
on the RAM implementation of the dictionaries.
-/

@[expose] public section
noncomputable section
namespace CVP.OnlinePairing
open PairStream PairMoments GroupMoments TreeInduction
open scoped ENNReal NNReal

variable {α κ : Type*} [DecidableEq κ]

/-- Restrict a partner test to actual endpoints. An empty bucket has
zero partner mass, even if it has no supported representative. -/
theorem partner_support (key : α → κ) (μ : α → ℝ≥0∞) (q : ℝ≥0∞)
    (hyp : ∀ a, μ a ≠ 0 → avg μ (equalKeys key a) ≤ q) :
    PartnerBound key μ q := by
  intro a
  by_cases h : ∃ b, μ b ≠ 0 ∧ key b = key a
  · obtain ⟨b, hb, e⟩ := h
    have eq : equalKeys key a = equalKeys key b := by funext x; simp [equalKeys, e]
    rw [eq]
    exact hyp b hb
  · have eq : avg μ (equalKeys key a) = 0 := by
      apply tsum_eq_zero_iff.mpr
      intro b
      by_cases nz : μ b = 0
      · simp [nz]
      · have ne : key a ≠ key b := fun e => h ⟨b, nz, e.symm⟩
        simp [equalKeys, ne]
    rw [eq]
    exact zero_le

variable (R : Rules α κ) (m : ℕ) (r : ℝ≥0) (p : PMF α) (k : ℕ) (q : ℕ → ℝ≥0)

def tests (good : α → Prop) [DecidablePred good] (x : α) : ℝ≥0∞ := if good x then 1 else 0

/-- The reference measure at input level j, for 1 ≤ j ≤ k.
The leaf is at j = k+1 and has measure r times p. -/
def childRef (j : ℕ) := sideMass m r p (below R j) (k-j)

def SupportedCaps : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → ∀ a, childRef R m r p k j a ≠ 0 →
    avg (childRef R m r p k j) (equalKeys (R.key j) a) ≤ q j

theorem caps (h : SupportedCaps R m r p k q) : PartnerCaps R m r p k q := by
  intro i hi
  exact partner_support _ _ _ (h (i+1) (by omega) hi)

/-- The unrestricted reference recurrence includes the factor m at the
root and at each internal level. -/
theorem recurrence {j : ℕ} (hj : j < k) :
    childRef R m r p k j =
      scaleBy m (mass (below R (j+1)) (childRef R m r p k (j+1))) := by
  rw [childRef, show k-j = k-(j+1)+1 by omega, sideMass, childRef]
  have e : down (below R j) = below R (j+1) := by
    simp only [down, below, Nat.add_right_comm _ 1 j, Nat.add_assoc]
  rw [e]

theorem tests_finite {μ : α → ℝ≥0∞} (h : FiniteMass μ)
    (good : α → Prop) [DecidablePred good] : avg μ (tests good) ≠ ∞ := by
  have le : avg μ (tests good) ≤ avg μ (fun _ => 1) :=
    avg_mono _ fun x => by unfold tests; split <;> simp
  simp only [avg, mul_one] at le
  exact ne_top_of_le_ne_top h le

/-- The sole application inputs are local bounds on reference partner
masses and positivity of the target. The finite experiment itself is
independent of r and of all the error parameters. -/
theorem hit_probability [NeZero m] (good : α → Prop) [DecidablePred good]
    (middle : SupportedCaps R m r p k q)
    (root : partners R (sideMass m r p R k) (tests good) (q 0))
    (small : loss k q < 1) (positive : 0 < avg (rootMass R m r p k) (tests good))
    {T B : ℕ} (ht : 0 < T) (hb : 0 < B) :
    let z := (avg (rootMass R m r p k) (tests good)).toReal
    let M := (∑' x, rootMass R m r p k x).toReal
    (1 - loss k q)^4 * z / (1 + 2 * (q 0 : ℝ) + z) -
        (2 * (m : ℝ))^(k+1) * (r : ℝ) / T - M / B ≤
      ((Poisson.iid (Poisson.routed m p k) T).toOuterMeasure
        {xs | ∃ x ∈ capped R T B xs, good x}).toReal := by
  have finite := root_finite R m r p k
  have bit (x) : tests good x * tests good x = tests good x := by
    unfold tests; split <;> simp
  have stats := root_control R m r p k q (caps R m r p k q middle) small
    (tests good) bit root
  have ans := Poisson.capped_from_moments R
    ((Fintype.card (Digit m) : ℝ≥0)^(k+1) * r) (Poisson.routed m p k) good
    (lower k q) _ (q 0) positive ENNReal.ofReal_ne_top
    (tests_finite finite good) ENNReal.coe_ne_top ht hb (rootMass R m r p k)
    finite stats.upper (stats.lower (tests good)) stats.second
  have norm : (((Fintype.card (Digit m) : ℝ≥0)^(k+1)*r : ℝ≥0) : ℝ) =
      (2 * (m : ℝ))^(k+1) * (r : ℝ) := by simp [Digit, Nat.mul_comm m 2]
  rw [lower, ENNReal.toReal_ofReal (sub_nonneg.mpr small.le), ENNReal.coe_toReal, norm] at ans
  exact ans

end CVP.OnlinePairing
