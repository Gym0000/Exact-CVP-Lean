module

public import GDD.Sampling.Scalar
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Log

/-! # Rational truncation windows and direct indexing of their legal integers -/

public section

namespace GDD.Sampling

/-- The two legal domains of the finite scalar sampler, with a rational center. -/
inductive ScalarDomain where
  | shifted (c : ℚ)
  | centeredNonzero
  deriving DecidableEq

namespace ScalarDomain

/-- Center used in the squared distances. -/
def center : ScalarDomain → ℚ
  | .shifted c => c
  | .centeredNonzero => 0

def legal : ScalarDomain → ℤ → Prop
  | .shifted _, _ => True
  | .centeredNonzero, k => k ≠ 0

/-- A nearest legal integer. At a shifted half-integer the smaller one is chosen;
for the centered nonzero law choose `1`. -/
def mode : ScalarDomain → ℤ
  | .shifted c => -round (-c)
  | .centeredNonzero => 1

theorem mode_legal (d : ScalarDomain) : d.legal d.mode := by cases d <;> simp [legal, mode]

theorem mode_distance_le_one (d : ScalarDomain) :
    |(d.mode : ℝ) - (d.center : ℝ)| ≤ 1 := by
  have h : |(d.mode : ℚ) - d.center| ≤ 1 := by
    cases d with
    | centeredNonzero => norm_num [mode, center]
    | shifted c =>
      simp only [mode, center, Int.cast_neg]
      rw [show -(round (-c) : ℚ) - c = -c - round (-c) by ring]
      exact (abs_sub_round (-c)).trans (by norm_num)
  exact_mod_cast h

theorem mode_distance_le (d : ScalarDomain) {k : ℤ} (hk : d.legal k) :
    |(d.mode : ℝ) - (d.center : ℝ)| ≤ |(k : ℝ) - (d.center : ℝ)| := by
  have h : |(d.mode : ℚ) - d.center| ≤ |(k : ℚ) - d.center| := by
    cases d with
    | centeredNonzero =>
      change k ≠ 0 at hk
      simpa [mode, center] using (show (1 : ℚ) ≤ |(k : ℚ)| from by
        exact_mod_cast (Int.one_le_abs hk))
    | shifted c =>
      simp only [mode, center, Int.cast_neg]
      convert round_le (-c) (-k) using 1
      all_goals
        congr 1
        push_cast
        ring
  exact_mod_cast h

theorem mode_add_nat_legal (d : ScalarDomain) (j : ℕ) : d.legal (d.mode + j) := by
  cases d with
  | shifted _ => trivial
  | centeredNonzero =>
    simp only [mode, legal]
    omega

end ScalarDomain

/-- The smallest power of two whose square bounds the positive squared width `q`;
the power is at least one. Only rational integer rounding is used. -/
def scalarCeilWidth (q : ℚ) : ℕ := 2 ^ Nat.clog 4 ⌈q⌉₊

theorem scalarCeilWidth_pos (q : ℚ) : 0 < scalarCeilWidth q := by
  unfold scalarCeilWidth
  positivity

theorem scalarCeilWidth_bounds {q : ℚ} (hq : 0 < q) :
    max 1 (Real.sqrt (q : ℝ)) ≤ (scalarCeilWidth q : ℝ) ∧
      (scalarCeilWidth q : ℝ) < 2 * max 1 (Real.sqrt (q : ℝ)) := by
  have hq₀ : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hb : (1 : ℝ) ≤ (scalarCeilWidth q : ℝ) := by exact_mod_cast scalarCeilWidth_pos q
  have hsq (k : ℕ) : ((2 ^ k : ℕ) : ℝ) ^ 2 = ((4 ^ k : ℕ) : ℝ) := by
    push_cast
    rw [← pow_mul, mul_comm k, pow_mul]
    norm_num
  refine ⟨max_le hb ?_, ?_⟩
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hq₀, scalarCeilWidth, hsq]
    exact_mod_cast (Nat.le_ceil q).trans (show (⌈q⌉₊ : ℚ) ≤ (4 ^ Nat.clog 4 ⌈q⌉₊ : ℕ) by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 4) ⌈q⌉₊)
  · unfold scalarCeilWidth
    cases hk : Nat.clog 4 ⌈q⌉₊ with
    | zero =>
      simp only [pow_zero, Nat.cast_one]
      linarith [le_max_left (1 : ℝ) (Real.sqrt (q : ℝ))]
    | succ k =>
      have hlt : (4 ^ k : ℕ) < ⌈q⌉₊ := Nat.pow_lt_of_lt_clog (hk ▸ Nat.lt_succ_self k)
      have hreal : ((4 ^ k : ℕ) : ℝ) < (q : ℝ) := by
        exact_mod_cast (Nat.lt_ceil.mp hlt : ((4 ^ k : ℕ) : ℚ) < q)
      have hlt' : ((2 ^ k : ℕ) : ℝ) < Real.sqrt (q : ℝ) := by
        apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rwa [hsq, Real.sq_sqrt hq₀]
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm _ (2 : ℝ)]
      exact mul_lt_mul_of_pos_left (hlt'.trans_le (le_max_right _ _)) (by norm_num)

/-- Radius of the integer truncation window, with integer upper width `b` and tail parameter `T`. -/
def scalarRadius (b T : ℕ) : ℕ := 4 * b * T

theorem scalarRadius_eq (b T : ℕ) : scalarRadius b T = 4 * b * T := by
  unfold scalarRadius
  rfl

def scalarWindowLo (d : ScalarDomain) (b T : ℕ) : ℤ :=
  ⌈d.center - (scalarRadius b T : ℚ)⌉

def scalarWindowHi (d : ScalarDomain) (b T : ℕ) : ℤ :=
  ⌊d.center + (scalarRadius b T : ℚ)⌋

def scalarWindow (d : ScalarDomain) (b T : ℕ) : Set ℤ :=
  {k | d.legal k ∧ scalarWindowLo d b T ≤ k ∧ k ≤ scalarWindowHi d b T}

theorem mem_scalarWindow_iff (d : ScalarDomain) (b T : ℕ) (k : ℤ) :
    k ∈ scalarWindow d b T ↔ d.legal k ∧ |(k : ℝ) - (d.center : ℝ)| ≤ (scalarRadius b T : ℝ) := by
  unfold scalarWindow
  change (d.legal k ∧ _ ∧ _) ↔ _
  rw [scalarWindowLo, scalarWindowHi, Int.ceil_le, Int.le_floor, and_congr_right_iff]
  intro _
  have he : (d.center - (scalarRadius b T : ℚ) ≤ (k : ℚ) ∧
      (k : ℚ) ≤ d.center + (scalarRadius b T : ℚ)) ↔
      |(k : ℚ) - d.center| ≤ (scalarRadius b T : ℚ) := by
    rw [abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [he]
  exact_mod_cast (Iff.rfl : |(k : ℚ) - d.center| ≤ (scalarRadius b T : ℚ) ↔ _)

@[simp] theorem scalarWindowLo_nonzero (b T : ℕ) :
    scalarWindowLo .centeredNonzero b T = -(scalarRadius b T : ℤ) := by
  simp [scalarWindowLo, ScalarDomain.center, Int.ceil_neg]

@[simp] theorem scalarWindowHi_nonzero (b T : ℕ) :
    scalarWindowHi .centeredNonzero b T = (scalarRadius b T : ℤ) := by
  simp [scalarWindowHi, ScalarDomain.center]

/-- The number of legal integer indices. The centered nonzero window removes zero. -/
def scalarWindowCount (d : ScalarDomain) (b T : ℕ) : ℕ :=
  match d with
  | .shifted _ => (scalarWindowHi d b T + 1 - scalarWindowLo d b T).toNat
  | .centeredNonzero => 2 * scalarRadius b T

/-- Decode an index by arithmetic on the endpoints. Valid indices are
strictly below `scalarWindowCount`. -/
def scalarWindowValue (d : ScalarDomain) (b T i : ℕ) : ℤ :=
  match d with
  | .shifted _ => scalarWindowLo d b T + i
  | .centeredNonzero =>
    let k : ℤ := (i : ℤ) - (scalarRadius b T : ℤ)
    if 0 ≤ k then k + 1 else k

def scalarWindowIndex (d : ScalarDomain) (b T : ℕ) (k : ℤ) : ℕ :=
  match d with
  | .shifted _ => (k - scalarWindowLo d b T).toNat
  | .centeredNonzero =>
    (k + (scalarRadius b T : ℤ) - if 0 < k then 1 else 0).toNat

theorem scalarWindowValue_mem {d : ScalarDomain} {b T i : ℕ} (hi : i < scalarWindowCount d b T) :
    scalarWindowValue d b T i ∈ scalarWindow d b T := by
  cases d with
  | shifted c =>
    simp only [scalarWindow, Set.mem_ofPred_eq, scalarWindowValue, ScalarDomain.legal, true_and]
    simp only [scalarWindowCount] at hi
    omega
  | centeredNonzero =>
    simp only [scalarWindow, Set.mem_ofPred_eq, scalarWindowValue, ScalarDomain.legal,
      scalarWindowLo_nonzero, scalarWindowHi_nonzero]
    simp only [scalarWindowCount] at hi
    split <;> omega

theorem scalarWindowIndex_lt {d : ScalarDomain} {b T : ℕ} {k : ℤ} (hk : k ∈ scalarWindow d b T) :
    scalarWindowIndex d b T k < scalarWindowCount d b T := by
  cases d with
  | shifted c =>
    simp only [scalarWindow, Set.mem_ofPred_eq, ScalarDomain.legal, true_and] at hk
    simp only [scalarWindowIndex, scalarWindowCount]
    omega
  | centeredNonzero =>
    simp only [scalarWindow, Set.mem_ofPred_eq, ScalarDomain.legal,
      scalarWindowLo_nonzero, scalarWindowHi_nonzero] at hk
    simp only [scalarWindowIndex, scalarWindowCount]
    split <;> omega

theorem scalarWindowIndex_value (d : ScalarDomain) (b T i : ℕ) :
    scalarWindowIndex d b T (scalarWindowValue d b T i) = i := by
  cases d with
  | shifted c => simp [scalarWindowIndex, scalarWindowValue]
  | centeredNonzero =>
    simp only [scalarWindowIndex, scalarWindowValue]
    split <;> split <;> omega

theorem scalarWindowValue_index {d : ScalarDomain} {b T : ℕ} {k : ℤ} (hk : k ∈ scalarWindow d b T) :
    scalarWindowValue d b T (scalarWindowIndex d b T k) = k := by
  cases d with
  | shifted c =>
    simp only [scalarWindow, Set.mem_ofPred_eq, ScalarDomain.legal, true_and] at hk
    simp only [scalarWindowIndex, scalarWindowValue]
    omega
  | centeredNonzero =>
    simp only [scalarWindow, Set.mem_ofPred_eq, ScalarDomain.legal,
      scalarWindowLo_nonzero, scalarWindowHi_nonzero] at hk
    simp only [scalarWindowIndex, scalarWindowValue]
    split <;> split <;> omega

/-- Direct bijection from a dense index range to the legal truncated integers. -/
def scalarWindowEquiv (d : ScalarDomain) (b T : ℕ) :
    Fin (scalarWindowCount d b T) ≃ scalarWindow d b T where
  toFun i := ⟨scalarWindowValue d b T i, scalarWindowValue_mem i.isLt⟩
  invFun k := ⟨scalarWindowIndex d b T k, scalarWindowIndex_lt k.2⟩
  left_inv i := Fin.ext (scalarWindowIndex_value d b T i)
  right_inv k := Subtype.ext (scalarWindowValue_index k.2)

theorem scalarWindowEquiv_apply (d : ScalarDomain) (b T : ℕ) (i : Fin (scalarWindowCount d b T)) :
    (scalarWindowEquiv d b T i : ℤ) = scalarWindowValue d b T i := by
  unfold scalarWindowEquiv
  rfl

theorem scalarWindowCount_le (d : ScalarDomain) (b T : ℕ) :
    scalarWindowCount d b T ≤ 2 * scalarRadius b T + 1 := by
  cases d with
  | centeredNonzero => simp [scalarWindowCount]
  | shifted c =>
    let d := ScalarDomain.shifted c
    have hlo : d.center - (scalarRadius b T : ℚ) ≤ (scalarWindowLo d b T : ℚ) :=
      Int.le_ceil _
    have hhi : (scalarWindowHi d b T : ℚ) ≤ d.center + (scalarRadius b T : ℚ) :=
      Int.floor_le _
    have h : scalarWindowHi d b T - scalarWindowLo d b T ≤ 2 * (scalarRadius b T : ℤ) := by
      exact_mod_cast (show (scalarWindowHi d b T : ℚ) - (scalarWindowLo d b T : ℚ) ≤
        2 * (scalarRadius b T : ℚ) by linarith)
    change (scalarWindowHi d b T + 1 - scalarWindowLo d b T).toNat ≤ _
    omega

end GDD.Sampling
