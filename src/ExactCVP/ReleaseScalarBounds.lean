import GDD.Sampling.ScalarSampler
import Mathlib
import ExactCVP.ReleaseScalarBoundsWidths

/-!
# Polynomial resource and width bounds for GDD's shifted scalar sampler

Use `shifted_scalar_bounds` with the four input magnitude bounds, or
`intrinsic_bounds` with the computed maximum input width. The tolerance is
`1 / 2 ^ p` and q is the squared width. The cap is quadratic in p and the
entire IID tape has at most `774840978 * (p + 3)^2 * (w + 4*p + 42)` bits.

The executable functions `width`, `nearest`, `count`, `indexBits`, `coinBits`,
`attempts`, `tapeBits`, `decode`, `exponentNum`, `exponentDen`, `cutoffNumerator`
and `run` use integer arithmetic. The probability-law identity is
`scalarSampler_eq_run`. The supplied coin numerator function is arbitrary.
These are bounds on rejection steps, tape consumption and operand widths.
-/

namespace CVPRelease.ScalarBounds

open GDD.Sampling

/-- Computable common input width. No sign bit is charged in w. -/
def inputBits (q c : ℚ) : ℕ := max (ratBits q) (ratBits c)

theorem inputBits_le {q c : ℚ} {w : ℕ} :
    inputBits q c ≤ w ↔
      (q.num.natAbs.size ≤ w ∧ q.den.size ≤ w) ∧
      (c.num.natAbs.size ≤ w ∧ c.den.size ≤ w) := by
  rw [inputBits, max_le_iff, ratBits_le, ratBits_le]

/-- The scalar resources are stated on the definitions used by GDD. All
upper bounds here count bits or trials, never the points of the window. -/
structure ResourceBounds (q c : ℚ) (w p : ℕ) : Prop where
  tail : scalarBudgetT (1 / 2 ^ p) = p + 3
  cap : scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)) = 774840978 * (p + 3) ^ 2
  coinExact : scalarBudgetCoinBits (1 / 2 ^ p) = p + 5 + (774840978 * (p + 3) ^ 2 - 1).size
  coin : scalarBudgetCoinBits (1 / 2 ^ p) ≤ 3 * p + 37
  index : scalarIndexBits (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) ≤
    (w + 1) / 2 + p + 5
  block : scalarIndexBits (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) +
    scalarBudgetCoinBits (1 / 2 ^ p) ≤ w + 4 * p + 42
  tape : scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)) *
    (scalarIndexBits (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) +
      scalarBudgetCoinBits (1 / 2 ^ p)) ≤ 774840978 * (p + 3) ^ 2 * (w + 4 * p + 42)
  ceilSize : (⌈q⌉₊).size ≤ w
  widthSize : (scalarCeilWidth q).size ≤ (w + 1) / 2 + 1
  radiusSize : (scalarRadius (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))).size ≤
    (w + 1) / 2 + p + 4
  countSize : (scalarWindowCount (.shifted c) (scalarCeilWidth q)
    (scalarBudgetT (1 / 2 ^ p))).size ≤ (w + 1) / 2 + p + 5
  capSize : (scalarBudgetJ (scalarBudgetT (1 / 2 ^ p))).size ≤ 2 * p + 32
  coinScaleSize : (2 ^ scalarBudgetCoinBits (1 / 2 ^ p) : ℕ).size ≤ 3 * p + 38
  indexScaleSize : (2 ^ scalarIndexBits (.shifted c) (scalarCeilWidth q)
    (scalarBudgetT (1 / 2 ^ p)) : ℕ).size ≤ (w + 1) / 2 + p + 6

/-- These resource estimates are uniform in the center, including the
cost of reserving all index bits. -/
theorem resource_bounds {q : ℚ} (c : ℚ) {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hp : 1 ≤ p) : ResourceBounds q c w p := by
  have hi := scalarIndexBits_le (.shifted c) hq hw hp
  have hh := scalarBudgetCoinBits_le hp
  refine ⟨scalarBudgetT_eq p, scalarBudgetJ_dyadic p, ?_, hh, hi, by omega,
    tape_le _ hq hw hp, (Nat.size_le_size (ceil_le_num hq)).trans (ratBits_le.mp hw).1,
    scalarCeilWidth_size hq hw, radius_size hq hw hp, count_size _ hq hw hp, ?_, ?_, ?_⟩
  · rw [scalarBudgetCoinBits_eq, coinBits, bits_eq_size]
    rfl
  · rw [scalarBudgetJ_dyadic]
    exact attempts_size hp
  · rw [Nat.size_pow]
    omega
  · rw [Nat.size_pow]
    omega

/-- One certificate for the entire shifted sampler, including both endpoints,
all legal proposals, the fallback, and every possible returned value. -/
structure ShiftedBounds (q c : ℚ) (w p : ℕ) : Prop extends ResourceBounds q c w p where
  lo : signedBits (scalarWindowLo (.shifted c) (scalarCeilWidth q)
    (scalarBudgetT (1 / 2 ^ p))) ≤ w + p + 5
  hi : signedBits (scalarWindowHi (.shifted c) (scalarCeilWidth q)
    (scalarBudgetT (1 / 2 ^ p))) ≤ w + p + 5
  cutoffProduct : ((coinBits p : ℤ) * exponentDen q c).natAbs.size ≤ 3 * w + p + 6
  candidate : ∀ k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)),
    CandidateBounds q c w p k
  mode : CandidateBounds q c w p (ScalarDomain.shifted c).mode
  returned : ∀ (h : ℕ) (a : ℤ → ℕ), ∀ k ∈ (scalarSampler (.shifted c) q (1 / 2 ^ p) h a).support,
    CandidateBounds q c w p k

theorem shifted_bounds {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) : ShiftedBounds q c w p := by
  obtain ⟨hl, hu⟩ := endpoint_signedBits hq hw hc hp
  exact ⟨resource_bounds c hq hw hp, hl, hu, cutoff_product_size hq hw hc hp,
    fun _ hk => candidate_bounds hq hw hc hp hk, mode_bounds hq hw hc hp,
    fun h a _ hk => sampler_support_bounds hq hw hc hp h a hk⟩

/-- Main theorem with the four magnitude hypotheses written out. No
integrality, sign, or distance-to-origin condition is imposed on c. -/
theorem shifted_scalar_bounds {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hp : 1 ≤ p)
    (hqn : q.num.natAbs.size ≤ w) (hqd : q.den.size ≤ w)
    (hcn : c.num.natAbs.size ≤ w) (hcd : c.den.size ≤ w) :
    ShiftedBounds q c w p :=
  shifted_bounds hq (ratBits_le.mpr ⟨hqn, hqd⟩) (ratBits_le.mpr ⟨hcn, hcd⟩) hp

/-- Instantiate w directly from the rational inputs. -/
theorem intrinsic_bounds {q : ℚ} (c : ℚ) {p : ℕ} (hq : 0 < q) (hp : 1 ≤ p) :
    ShiftedBounds q c (inputBits q c) p :=
  shifted_bounds hq (le_max_left _ _) (le_max_right _ _) hp

/-- An integral shift translates the two endpoints by the same amount. -/
theorem integer_count (z : ℤ) (b T : ℕ) :
    scalarWindowCount (.shifted z) b T = 2 * scalarRadius b T + 1 := by
  rw [scalarWindowCount, scalarWindowHi, scalarWindowLo, ScalarDomain.center,
    Int.floor_add_natCast, Int.ceil_sub_natCast, Int.floor_intCast, Int.ceil_intCast]
  omega

/-- For squared width 4^n the count grows exponentially in n, whereas
the number of index bits grows by exactly one per increment of n. -/
theorem exponential_width_family (z : ℤ) (n p : ℕ) :
    let d := ScalarDomain.shifted z
    let b := scalarCeilWidth ((4 : ℚ) ^ n)
    let T := scalarBudgetT (1 / 2 ^ p)
    b = 2 ^ n ∧ scalarWindowCount d b T = (p + 3) * 2 ^ (n + 3) + 1 ∧
      scalarIndexBits d b T = (p + 3).size + n + 3 := by
  have hb : scalarCeilWidth ((4 : ℚ) ^ n) = 2 ^ n := by
    have he : (4 : ℚ) ^ n = ((4 ^ n : ℕ) : ℚ) := by push_cast; rfl
    rw [scalarCeilWidth, he, Nat.ceil_natCast, Nat.clog_pow 4 _ (by decide)]
  dsimp only
  refine ⟨hb, ?_⟩
  rw [hb, scalarBudgetT_eq, scalarIndexBits, integer_count, scalarRadius_eq]
  have hr : 2 * (4 * 2 ^ n * (p + 3)) = (p + 3) * 2 ^ (n + 3) := by
    rw [pow_add]
    ring
  rw [hr, clog_two_eq_size, Nat.add_sub_cancel, ← Nat.shiftLeft_eq_mul_pow,
    Nat.size_shiftLeft (by omega : p + 3 ≠ 0), Nat.add_assoc]
  exact ⟨rfl, rfl⟩

end CVPRelease.ScalarBounds
