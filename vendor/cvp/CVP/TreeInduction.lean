module

public import CVP.GroupMoments
public import CVP.PoissonHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factorial moments all the way from the leaves to the root

A depth of k+1 consists of k closing levels and one full root. Reference
masses are defined by the unrestricted matching recurrence. Only the
one-ended partner bounds and the leaf law are supplied by an application.
-/

@[expose] public section
noncomputable section
namespace CVP.TreeInduction
open PairStream PairMoments GroupMoments
open Poisson (routedStream routed stream leafLists children)
open scoped ENNReal NNReal

variable {α κ : Type*} [DecidableEq κ] (R : Rules α κ) (m : ℕ) (r : ℝ≥0) (p : PMF α)

/-- Reference measure on one side at the top of this subtree.
The rank, lattice, and meaning of a bucket are immaterial here. -/
def sideMass : Rules α κ → ℕ → (α → ℝ≥0∞)
  | _, 0 => fun x => ↑r * p x
  | S, k+1 => scaleBy m (mass (down S) (sideMass (down S) k))

def rootMass (k : ℕ) := scaleBy m (mass R (sideMass m r p R k))

theorem side_finite (k : ℕ) : FiniteMass (sideMass m r p R k) := by
  induction k generalizing R with
  | zero =>
    simp only [FiniteMass, sideMass, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    exact ENNReal.coe_ne_top
  | succ k ih =>
    rw [sideMass]
    exact scaleBy_finite _ (reference_finite _ _ (ih (down R)) (ih (down R)))

theorem root_finite (k : ℕ) : FiniteMass (rootMass R m r p k) :=
  scaleBy_finite _ (reference_finite _ _ (side_finite R m r p k) (side_finite R m r p k))

/-- The j-th rule below the current root. -/
def below (j : ℕ) : Rules α κ :=
  ⟨fun i => R.key (i+j), fun i => R.combine (i+j)⟩

def PartnerCaps (k : ℕ) (q : ℕ → ℝ≥0) : Prop :=
  ∀ i < k, PartnerBound (R.key (i+1))
    (sideMass m r p (below R (i+1)) (k-(i+1))) (q (i+1))

def loss (k : ℕ) (q : ℕ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range k, (2:ℝ)^(i+1) * (q (i+1) : ℝ)

def shifted (q : ℕ → ℝ≥0) := fun i => q (i+1)
def lower (k : ℕ) (q : ℕ → ℝ≥0) := ENNReal.ofReal (1 - loss k q)

theorem loss_nonneg (k : ℕ) (q : ℕ → ℝ≥0) : 0 ≤ loss k q := by
  unfold loss
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem loss_succ (k : ℕ) (q : ℕ → ℝ≥0) :
    loss (k+1) q = 2 * loss k (shifted q) + 2 * (q 1 : ℝ) := by
  rw [loss, Finset.sum_range_succ', loss, Finset.mul_sum]
  simp only [shifted, Nat.zero_add, pow_one]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ' (2:ℝ) (i+1), mul_assoc]

theorem loss_step {k : ℕ} {q : ℕ → ℝ≥0} (h : loss (k+1) q < 1) :
    loss k (shifted q) < 1 ∧ lower (k+1) q + 2 * (q 1 : ℝ≥0∞) ≤
      lower k (shifted q) * lower k (shifted q) := by
  have h' : loss k (shifted q) < 1 := by
    rw [loss_succ] at h
    linarith [(q 1).coe_nonneg]
  refine ⟨h', ?_⟩
  rw [lower, lower, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by linarith) (by positivity),
    ← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  rw [loss_succ]
  nlinarith [sq_nonneg (loss k (shifted q))]

variable [NeZero m]

def sides (k : ℕ) : PMF (Sides m α) :=
  (routedStream m r p k).map fun xs => leafLists (layers R k xs)

def child : ℕ → PMF (List α)
  | 0 => stream r p
  | k+1 => (routedStream m r p k).map (subOut (down R) k)

theorem child_factor (k : ℕ) : Factored (sides R m r p k) (child R m r p k) := by
  intro ys
  cases k with
  | zero => exact Poisson.leaf_product r p ys
  | succ k =>
    have eq : sides R m r p (k+1) =
        (routedStream m r p (k+1)).map (fun xs i => subOut (down R) k (children xs i)) := by
      apply PMF.ext
      intro y
      rw [sides, PMF.map_apply, PMF.map_apply]
      apply tsum_congr
      intro xs
      by_cases h : xs ∈ (routedStream m r p (k+1)).support
      · rw [show leafLists (layers R (k+1) xs) =
          (fun i => subOut (down R) k (children xs i)) from
          funext (ordered_children R k xs (Poisson.routedStream_depth r p _ _ h))]
      · simp [(PMF.apply_eq_zero_iff ..).mpr h]
    rw [eq]
    exact Poisson.child_processed r p k (fun _ => subOut (down R) k) ys

theorem sub_bags (k : ℕ) :
    SameBags ((routedStream m r p k).map (subOut R k))
      ((sides R m r p k).map (collect R false (List.finRange m))) := by
  rw [sides, PMF.map_comp]
  exact sameBags_map _ _ _ (fun xs _ => subOut_bag R xs k)

theorem full_bags (k : ℕ) :
    SameBags ((routedStream m r p k).map (outputs R))
      ((sides R m r p k).map (collect R true (List.finRange m))) := by
  rw [sides, PMF.map_comp]
  exact sameBags_map _ _ _ fun xs hx =>
    outputs_bag R xs k (Poisson.routedStream_depth r p k xs hx)

/-- First and factorial second moment induction for an arbitrary depth.
No independence or moment hypothesis for an internal stream remains. -/
theorem side_control (k : ℕ) (q : ℕ → ℝ≥0)
    (partners : PartnerCaps R m r p k q) (small : loss k q < 1) :
    Control (child R m r p k) (sideMass m r p R k) (lower k q) := by
  induction k generalizing R q with
  | zero =>
    rw [lower, show loss 0 q = 0 by simp [loss], sub_zero, ENNReal.ofReal_one]
    exact Poisson.leaf_control r p
  | succ k ih =>
    have next : PartnerCaps (down R) m r p k (shifted q) := by
      intro i hi
      have hi' := partners (i+1) (by omega)
      rw [show k+1-(i+1+1) = k-(i+1) by omega] at hi'
      exact hi'
    obtain ⟨hs, step⟩ := loss_step small
    have hp := ih (down R) (shifted q) next hs
    have here := partners 0 (by omega)
    rw [show k+1-(0+1) = k by omega] at here
    rw [sideMass, child]
    exact (sub_bags (down R) m r p k).control
      (middle_groups _ (child_factor (down R) m r p k) hp (side_finite (down R) m r p k)
        here ENNReal.coe_ne_top step)

theorem root_control (k : ℕ) (q : ℕ → ℝ≥0)
    (partners : PartnerCaps R m r p k q) (small : loss k q < 1)
    (f : α → ℝ≥0∞) (bit : ∀ a, f a * f a = f a)
    (root : GroupMoments.partners R (sideMass m r p R k) f (q 0)) :
    Root ((routedStream m r p k).map (outputs R)) (rootMass R m r p k)
      ((lower k q)^2) (q 0) f :=
  (full_bags R m r p k).root
    (root_groups R (child_factor R m r p k) (side_control R m r p k q partners small)
      f bit root)

end CVP.TreeInduction
