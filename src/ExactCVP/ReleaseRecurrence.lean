import CVP.TreeBudget
import Mathlib

/-!
# Comparing routed tree masses with levelwise reference masses

At depth `J = k + 1`, rule `j` consumes two inputs from level `j + 1`.
The unrestricted mass at level zero is the one used in the online pairing
theorem. The positive levels are its actual child masses, including the
scaled payload law at the leaves.

All mass comparisons are over extended nonnegative reals. In particular,
pushing a comparison through the matching operation requires no finiteness
assumption on the alphabet or on the comparison functions.
-/

noncomputable section

namespace CVPRelease.Recurrence

open CVP PairStream PairMoments GroupMoments TreeInduction OnlinePairing
open scoped ENNReal NNReal

variable {α κ : Type*}

section Sums

/-- Increasing the mass increases every nonnegative test integral. -/
theorem avg_mono_mass {u v : α → ℝ≥0∞} (h : u ≤ v) (f : α → ℝ≥0∞) :
    avg u f ≤ avg v f :=
  tsum_le_tsum (f := fun x => u x * f x) (g := fun x => v x * f x) fun x => mul_le_mul_left (h x) (f x)

/-- Scalars can be pulled out of the mass argument, even for infinite sums. -/
theorem avg_scale_mass (c : ℝ≥0∞) (u f : α → ℝ≥0∞) :
    avg (fun x => c * u x) f = c * avg u f := by
  simp only [avg, mul_assoc, ENNReal.tsum_mul_left]

end Sums

variable [DecidableEq κ] (R : Rules α κ) (m : ℕ) (r : ℝ≥0) (p : PMF α) (k : ℕ)

/-- The true unrestricted mass at depth `j`, used for `0 ≤ j ≤ k + 1`. -/
def μ : ℕ → α → ℝ≥0∞
  | 0 => rootMass R m r p k
  | j + 1 => childRef R m r p k j

theorem μ_root : μ R m r p k 0 = rootMass R m r p k := rfl

theorem μ_child (j : ℕ) : μ R m r p k (j + 1) = childRef R m r p k j := rfl

theorem μ_leaf : μ R m r p k (k + 1) = fun x => (r : ℝ≥0∞) * p x := by
  rw [μ_child, childRef, Nat.sub_self, sideMass]

theorem μ_finite (j : ℕ) : FiniteMass (μ R m r p k j) := by
  cases j with
  | zero => exact root_finite R m r p k
  | succ i => exact side_finite (below R i) m r p (k - i)

/-- The same group multiplier and depth-indexed matching rule apply at the
root and at each internal level. -/
theorem μ_step {j : ℕ} (hj : j < k + 1) :
    μ R m r p k j = scaleBy m (mass (below R j) (μ R m r p k (j + 1))) := by
  cases j with
  | zero => rfl
  | succ i => exact OnlinePairing.recurrence R m r p k (Nat.lt_of_succ_lt_succ hj)

/-- Matching is monotone before the group multiplier is applied. -/
theorem mass_mono : Monotone (mass R) := by
  intro u v h y
  unfold mass reference pushMass
  apply avg_mono_mass
  intro e
  exact mul_le_mul_left (mul_le_mul' (h e.1) (h e.2)) _

/-- Each matching edge receives a factor from each of its two endpoints. -/
theorem mass_scale (c : ℝ≥0∞) (u : α → ℝ≥0∞) :
    mass R (fun x => c * u x) = fun y => c ^ 2 * mass R u y := by
  funext y
  unfold mass reference pushMass
  rw [← avg_scale_mass]
  apply congrArg (fun w => avg w _)
  funext e
  rw [sq, mul_mul_mul_comm c (u e.1) c, mul_assoc (c * c)]

/-- One full level of the routed tree. -/
def transfer (j : ℕ) (u : α → ℝ≥0∞) : α → ℝ≥0∞ :=
  scaleBy m (mass (below R j) u)

theorem transfer_mono (j : ℕ) : Monotone (transfer R m j) := by
  intro u v h y
  exact mul_le_mul_right (mass_mono (below R j) h y) (m : ℝ≥0∞)

theorem transfer_scale (j : ℕ) (c : ℝ≥0∞) (u : α → ℝ≥0∞) :
    transfer R m j (fun x => c * u x) = fun y => c ^ 2 * transfer R m j u y := by
  funext y
  unfold transfer
  rw [mass_scale]
  exact mul_left_comm _ _ _

/-- The cost of one factor per internal node of the subtree above the leaves. -/
def factor (c : ℝ≥0∞) (J j : ℕ) : ℝ≥0∞ := c ^ (2 ^ (J - j) - 1 : ℕ)

theorem factor_leaf (c : ℝ≥0∞) (J : ℕ) : factor c J J = 1 := by
  simp [factor]

/-- At a parent we pay once here and twice for the child subtree. -/
theorem factor_step (c : ℝ≥0∞) {J j : ℕ} (hj : j < J) :
    factor c J j = factor c J (j + 1) ^ 2 * c := by
  unfold factor
  rw [← pow_mul, ← pow_succ]
  congr 1
  rw [show J - j = J - (j + 1) + 1 by omega, pow_succ]
  have := Nat.two_pow_pos (J - (j + 1))
  omega

/-- The lower comparison is tested on a single matching step of the reference. -/
def LocalLower (ν : ℕ → α → ℝ≥0∞) (a : ℝ≥0∞) : Prop :=
  ∀ j, j < k + 1 → ∀ x, a * ν j x ≤ transfer R m j (ν (j + 1)) x

/-- The upper comparison is independent of the lower comparison. -/
def LocalUpper (ν : ℕ → α → ℝ≥0∞) (b : ℝ≥0∞) : Prop :=
  ∀ j, j < k + 1 → ∀ x, transfer R m j (ν (j + 1)) x ≤ b * ν j x

section Comparison

variable {R m r p k} {ν : ℕ → α → ℝ≥0∞} {a b : ℝ≥0∞}
    (hJ : ν (k + 1) = fun x => (r : ℝ≥0∞) * p x)
    (hl : LocalLower R m k ν a) (hu : LocalUpper R m k ν b)

include hJ

include hl in
theorem LocalLower.pointwise {j : ℕ} (hj : j ≤ k + 1) :
    (fun x => factor a (k + 1) j * ν j x) ≤ μ R m r p k j := by
  induction hj using Nat.decreasingInduction with
  | self => simp only [factor_leaf, one_mul, μ_leaf, hJ, le_refl]
  | of_succ i hi ih =>
    have step := transfer_mono R m i ih
    rw [transfer_scale] at step
    rw [μ_step R m r p k hi]
    refine le_trans ?_ step
    intro x
    dsimp only
    rw [factor_step a hi, mul_assoc]
    exact mul_le_mul_right (hl i hi x) _

include hu in
theorem LocalUpper.pointwise {j : ℕ} (hj : j ≤ k + 1) :
    μ R m r p k j ≤ fun x => factor b (k + 1) j * ν j x := by
  induction hj using Nat.decreasingInduction with
  | self => simp only [factor_leaf, one_mul, μ_leaf, hJ, le_refl]
  | of_succ i hi ih =>
    have step := transfer_mono R m i ih
    rw [transfer_scale] at step
    rw [μ_step R m r p k hi]
    refine le_trans step ?_
    intro x
    dsimp only
    rw [factor_step b hi, mul_assoc]
    exact mul_le_mul_right (hu i hi x) _

include hl hu in
/-- Exact leaf agreement and the two local inequalities suffice for every depth. -/
theorem pointwise {j : ℕ} (hj : j ≤ k + 1) (x : α) :
    a ^ (2 ^ (k + 1 - j) - 1 : ℕ) * ν j x ≤ μ R m r p k j x ∧
    μ R m r p k j x ≤ b ^ (2 ^ (k + 1 - j) - 1 : ℕ) * ν j x :=
  ⟨hl.pointwise hJ hj x, hu.pointwise hJ hj x⟩

include hl in
theorem LocalLower.test {j : ℕ} (hj : j ≤ k + 1) (f : α → ℝ≥0∞) :
    factor a (k + 1) j * avg (ν j) f ≤ avg (μ R m r p k j) f := by
  rw [← avg_scale_mass]
  exact avg_mono_mass (hl.pointwise hJ hj) f

include hu in
theorem LocalUpper.test {j : ℕ} (hj : j ≤ k + 1) (f : α → ℝ≥0∞) :
    avg (μ R m r p k j) f ≤ factor b (k + 1) j * avg (ν j) f := by
  rw [← avg_scale_mass]
  exact avg_mono_mass (hu.pointwise hJ hj) f

include hl hu in
/-- Event mass is a sum over the event itself. The set can be arbitrary,
without a decidability, countability or measurability requirement. -/
theorem event {j : ℕ} (hj : j ≤ k + 1) (s : Set α) :
    a ^ (2 ^ (k + 1 - j) - 1 : ℕ) * (∑' x : s, ν j x) ≤
      (∑' x : s, μ R m r p k j x) ∧
    (∑' x : s, μ R m r p k j x) ≤
      b ^ (2 ^ (k + 1 - j) - 1 : ℕ) * (∑' x : s, ν j x) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  constructor
  · apply tsum_le_tsum
    intro x
    exact hl.pointwise hJ hj x
  · apply tsum_le_tsum
    intro x
    exact hu.pointwise hJ hj x

include hl in
/-- The successful mass used by the online pairing bound. -/
theorem LocalLower.root_success (good : α → Prop) [DecidablePred good] :
    a ^ (2 ^ (k + 1) - 1 : ℕ) * avg (ν 0) (tests good) ≤
      avg (rootMass R m r p k) (tests good) :=
  hl.test hJ (Nat.zero_le _) (tests good)

include hu in
/-- Total root mass controls the charge for truncating the output stream. -/
theorem LocalUpper.root_total :
    (∑' x, rootMass R m r p k x) ≤ b ^ (2 ^ (k + 1) - 1 : ℕ) * ∑' x, ν 0 x := by
  simpa only [avg, mul_one, μ_root, factor, Nat.sub_zero] using
    hu.test hJ (Nat.zero_le _) (fun _ => 1)

include hu in
/-- Support inclusion needs no positivity or finiteness of the upper factor. -/
theorem LocalUpper.support {j : ℕ} (hj : j ≤ k + 1) {x : α}
    (hx : μ R m r p k j x ≠ 0) : ν j x ≠ 0 := by
  intro h
  have le := hu.pointwise hJ hj x
  simp only [h, mul_zero] at le
  exact hx (le_antisymm le zero_le)

include hu in
/-- Rule `j` reads level `j + 1`. Its bucket bound therefore has exponent
`2^(k-j) - 1`, which vanishes at the last rule. -/
theorem LocalUpper.key_mass {j : ℕ} (hj : j ≤ k) (x : α) :
    avg (childRef R m r p k j) (equalKeys (R.key j) x) ≤
      factor b k j * avg (ν (j + 1)) (equalKeys (R.key j) x) := by
  simpa only [μ_child, factor, Nat.succ_sub_succ_eq_sub] using
    hu.test hJ (Nat.succ_le_succ hj) (equalKeys (R.key j) x)

include hu in
/-- A bound for supported endpoints of the reference yields the same
budget for every actual key, including empty buckets. -/
theorem LocalUpper.key_bound {j : ℕ} (hj : j ≤ k) {Q : ℝ≥0∞}
    (hq : ∀ x, ν (j + 1) x ≠ 0 →
      factor b k j * avg (ν (j + 1)) (equalKeys (R.key j) x) ≤ Q) :
    PartnerBound (R.key j) (childRef R m r p k j) Q := by
  apply partner_support
  intro x hx
  exact (hu.key_mass hJ hj x).trans (hq x (hu.support hJ (Nat.succ_le_succ hj) hx))

include hu in
/-- The middle-level hypothesis of `OnlinePairing.hit_probability`, obtained
using only local reference estimates and exact agreement at the leaves. -/
theorem LocalUpper.supportedCaps {q : ℕ → ℝ≥0}
    (hq : ∀ j, 1 ≤ j → j ≤ k → ∀ x, ν (j + 1) x ≠ 0 →
      factor b k j * avg (ν (j + 1)) (equalKeys (R.key j) x) ≤ q j) :
    SupportedCaps R m r p k q := by
  intro j hj hk x _
  exact hu.key_bound hJ hk (hq j hj hk) x

include hu in
/-- For a good-output test, either orientation of the root kernel costs at
most the full mass of the matching bucket. -/
theorem LocalUpper.root_partners (good : α → Prop) [DecidablePred good] {Q : ℝ≥0∞}
    (hq : ∀ x, ν 1 x ≠ 0 → factor b k 0 * avg (ν 1) (equalKeys (R.key 0) x) ≤ Q) :
    partners R (sideMass m r p R k) (tests good) Q := by
  have bound : PartnerBound (R.key 0) (sideMass m r p R k) Q :=
    hu.key_bound hJ (Nat.zero_le k) hq
  have left (x y : α) : kernel R (tests good) x y ≤ equalKeys (R.key 0) x y := by
    by_cases h : R.key 0 x = R.key 0 y
    · simp only [kernel, mask, equalKeys, h, ite_true, tests]
      split <;> simp
    · simp [kernel, mask, equalKeys, h]
  constructor
  · intro x _
    exact (avg_mono _ (left x)).trans (bound x)
  · intro y _
    refine (avg_mono _ ?_).trans (bound y)
    intro x
    simpa only [equalKeys, eq_comm] using left x y

include hl hu in
/-- Apply the padded online pairing bound using reference estimates alone.
The input budget concerns the routed stream, while the key, success and
output estimates all refer to `ν`. The two root estimates stay in `ℝ≥0∞`
until we have a finite bound for the quantity converted to a real. -/
theorem padded [NeZero m] (good : α → Prop) [DecidablePred good]
    (hk : 3 ≤ k) (hm : m = 4 ^ (k + 1))
    (hkeys : ∀ j, j ≤ k → ∀ x, ν (j + 1) x ≠ 0 →
      factor b k j * avg (ν (j + 1)) (equalKeys (R.key j) x) ≤ TreeBudget.cap m j)
    {z : ℝ} (hz : 0 < z)
    (hs : ENNReal.ofReal (2 * z / 3) ≤ factor a (k + 1) 0 * avg (ν 0) (tests good))
    {i e w : ℕ} (hlen : (2 * (m : ℝ)) ^ (k + 1) * (r : ℝ) ≤ 2 ^ (i + w))
    (hout : factor b (k + 1) 0 * (∑' x, ν 0 x) ≤ ENNReal.ofReal (2 ^ (e + w))) :
    z / (3 + 3 * z) - 2 / (2 : ℝ) ^ (3 * w) ≤
      ((Poisson.iid (Poisson.routed m p k) (2 ^ (i + 4 * w))).toOuterMeasure
        {xs | ∃ x ∈ capped R (2 ^ (i + 4 * w)) (2 ^ (e + 4 * w)) xs, good x}).toReal := by
  refine TreeBudget.padded R r p k good hk hm
    (hu.supportedCaps hJ (fun j _ hj => hkeys j hj))
    (hu.root_partners hJ good (hkeys 0 (Nat.zero_le _))) hz ?_ hlen ?_
  · have finite := tests_finite (root_finite R m r p k) good
    exact (ENNReal.ofReal_le_iff_le_toReal finite).mp (hs.trans (hl.root_success hJ good))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((hu.root_total hJ).trans hout)

end Comparison

end CVPRelease.Recurrence
