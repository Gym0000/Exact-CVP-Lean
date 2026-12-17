import ExactCVP.ReleaseScalarParams
import ExactCVP.ReleaseScalarCoin

/-! # Computable scalar parameters and their identification with GDD

All numerical budgets below specify lengths or counts. In particular, the bit
length of the tape is not a bound on the time to compute a rounded numerator.
-/

namespace CVPRelease.Scalar

open GDD.Sampling G2.CVPBridge Fraction

/-- Integer upper bound on the width, from the rational squared width. -/
def width (q : ℚ) : ℕ := Nat.pow 2 (Nat.clog 4 (encode q).ceilNat)

def tailParameter (δ : ℚ) : ℕ := 1 + Nat.clog 2 ((natural 4).div (encode δ)).ceilNat

def attemptLimit (T : ℕ) : ℕ := (18 * Nat.pow 3 16) * Nat.pow T 2

def coinBits (δ : ℚ) : ℕ :=
  let J := attemptLimit (tailParameter δ)
  3 + Nat.clog 2 (((natural 4).mul (natural J)).div (encode δ)).ceilNat

def center : ScalarDomain → Fraction
  | .shifted c => encode c
  | .centeredNonzero => natural 0

def mode : ScalarDomain → ℤ
  | .shifted c => -(encode c).neg.nearest
  | .centeredNonzero => 1

/-- Closed lower endpoint, computed by rational ceiling. -/
def lo (d : ScalarDomain) (b T : ℕ) : ℤ :=
  ((center d).sub (natural (scalarRadius b T))).ceil

/-- Closed upper endpoint, computed by rational floor. -/
def hi (d : ScalarDomain) (b T : ℕ) : ℤ :=
  ((center d).add (natural (scalarRadius b T))).floor

def count (d : ScalarDomain) (b T : ℕ) : ℕ :=
  match d with
  | .shifted _ => (hi d b T + 1 - lo d b T).toNat
  | .centeredNonzero => 2 * scalarRadius b T

/-- Direct endpoint arithmetic. On the punctured domain the index at the
radius gives 1, skipping 0. -/
def value (d : ScalarDomain) (b T i : ℕ) : ℤ :=
  match d with
  | .shifted _ => lo d b T + i
  | .centeredNonzero =>
    let k := (i : ℤ) - scalarRadius b T
    if 0 ≤ k then k + 1 else k

def exponent (d : ScalarDomain) (q : ℚ) (k : ℤ) : Fraction :=
  let sq := fun z => ((integer z).sub (center d)).pow 2
  ((sq k).sub (sq (mode d))).div (encode q)

/-- Equality with the cutoff goes to zero, with no call to the grid routine. -/
def numerator (d : ScalarDomain) (q : ℚ) (h : ℕ) (k : ℤ) : ℕ :=
  let x := exponent d q k
  if (natural h).le x then 0 else Coin.rounded h x

def parameters (d : ScalarDomain) (q δ : ℚ) : Params :=
  let b := width q
  let T := tailParameter δ
  let h := coinBits δ
  ⟨attemptLimit T, h, count d b T, value d b T, mode d, numerator d q h⟩

/-- Total reserved random bits, even if a prefix determines the result. -/
def tapeBits (d : ScalarDomain) (q δ : ℚ) : ℕ := (parameters d q δ).bits

/-- The number of attempted blocks and the returned integer. -/
def run (d : ScalarDomain) (q δ : ℚ) : Tape (tapeBits d q δ) → ℕ × ℤ :=
  (parameters d q δ).run

/-- Deterministic finite-tape scalar program. -/
def program (d : ScalarDomain) (q δ : ℚ) (x : Fin (tapeBits d q δ) → Bool) : ℤ :=
  (run d q δ x).2

theorem width_eq (q : ℚ) : width q = scalarCeilWidth q := by
  rw [width, ceilNat_eq]
  rfl

theorem tailParameter_eq (δ : ℚ) : tailParameter δ = scalarBudgetT δ := by
  rw [tailParameter, natural_eq, Nat.cast_ofNat, div_eq, ceilNat_eq]
  rfl

theorem attemptLimit_eq (T : ℕ) : attemptLimit T = scalarBudgetJ T := by
  rw [scalarBudgetJ_eq]
  rfl

theorem coinBits_eq (δ : ℚ) : coinBits δ = scalarBudgetCoinBits δ := by
  simp only [coinBits, attemptLimit_eq, tailParameter_eq, natural_eq, Nat.cast_ofNat,
    mul_eq, div_eq, ceilNat_eq]
  rfl

theorem center_eq (d : ScalarDomain) : center d = encode d.center := by
  cases d <;> rfl

theorem mode_eq (d : ScalarDomain) : mode d = d.mode := by
  cases d with
  | shifted c => rw [mode, neg_eq, nearest_eq]; rfl
  | centeredNonzero => rfl

theorem lo_eq (d : ScalarDomain) (b T : ℕ) : lo d b T = scalarWindowLo d b T := by
  rw [lo, center_eq, natural_eq, sub_eq, ceil_eq]
  rfl

theorem hi_eq (d : ScalarDomain) (b T : ℕ) : hi d b T = scalarWindowHi d b T := by
  rw [hi, center_eq, natural_eq, add_eq, floor_eq]
  rfl

theorem count_eq (d : ScalarDomain) (b T : ℕ) : count d b T = scalarWindowCount d b T := by
  cases d with
  | shifted c => rw [count, hi_eq, lo_eq]; rfl
  | centeredNonzero => rfl

theorem value_eq (d : ScalarDomain) (b T : ℕ) : value d b T = scalarWindowValue d b T := by
  funext i
  cases d with
  | shifted c => rw [value, lo_eq]; rfl
  | centeredNonzero => rfl

theorem exponent_eq (d : ScalarDomain) (q : ℚ) (k : ℤ) :
    exponent d q k = encode (scalarRelativeExponent d q k) := by
  simp only [exponent, mode_eq, center_eq, integer_eq, sub_eq, pow_eq, div_eq]
  rfl

theorem numerator_eq (d : ScalarDomain) (q : ℚ) (h : ℕ) :
    numerator d q h = scalarCutoffNumerator d q h (roundedCoin h) := by
  funext k
  simp only [numerator, exponent_eq, natural_eq, le_eq, decide_eq_true_eq,
    Coin.rounded_eq, scalarCutoffNumerator]

theorem parameters_eq (d : ScalarDomain) (q δ : ℚ) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    let h := scalarBudgetCoinBits δ
    parameters d q δ =
      ⟨scalarBudgetJ T, h, scalarWindowCount d b T, scalarWindowValue d b T, d.mode,
        scalarCutoffNumerator d q h (roundedCoin h)⟩ := by
  simp only [parameters, width_eq, tailParameter_eq, coinBits_eq, attemptLimit_eq,
    count_eq, value_eq, mode_eq, numerator_eq]

theorem tapeBits_eq (d : ScalarDomain) (q δ : ℚ) :
    tapeBits d q δ = scalarBudgetJ (scalarBudgetT δ) *
      (scalarIndexBits d (scalarCeilWidth q) (scalarBudgetT δ) + scalarBudgetCoinBits δ) := by
  rw [tapeBits, parameters_eq]
  rfl

end CVPRelease.Scalar
