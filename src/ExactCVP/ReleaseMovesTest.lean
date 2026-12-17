import ExactCVP.ReleaseMovesBudget

/-!
# Closed-ball membership by integer arithmetic

An unreduced pair stores a numerator and a positive denominator. Addition
and squaring preserve this interpretation without normalization. A single
integer comparison then decides the squared-distance test exactly.
-/

namespace CVPRelease.Moves

open CVP.FixedMoves CVPBase.Distance

/-- Unreduced signed numerator and denominator, for the length test. -/
abbrev Fraction := ℤ × ℤ

def addFraction (a b : Fraction) : Fraction :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def squareFraction (a : Fraction) : Fraction :=
  (a.1 * a.1, a.2 * a.2)

def sumFraction {n : ℕ} (f : Fin n → Fraction) : Fraction :=
  (List.ofFn f).foldr addFraction (0, 1)

/-- Exact interpretation, with the sign of the denominator fixed. -/
def Represents (a : Fraction) (x : ℚ) : Prop :=
  0 < a.2 ∧ (a.1:ℚ) = x * a.2

variable {a b : Fraction} {x y : ℚ} {m n : ℕ}

theorem Represents.add (ha : Represents a x) (hb : Represents b y) :
    Represents (addFraction a b) (x+y) := by
  refine ⟨mul_pos ha.1 hb.1, ?_⟩
  simp only [addFraction, Int.cast_add, Int.cast_mul, ha.2, hb.2]
  ring

theorem Represents.square (ha : Represents a x) :
    Represents (squareFraction a) (x^2) := by
  refine ⟨mul_pos ha.1 ha.1, ?_⟩
  simp only [squareFraction, Int.cast_mul, ha.2]
  ring

theorem represents_sum {f : Fin n → Fraction} {g : Fin n → ℚ}
    (h : ∀ i, Represents (f i) (g i)) :
    Represents (sumFraction f) (∑ i, g i) := by
  induction n with
  | zero => simp [sumFraction, Represents]
  | succ n ih =>
    rw [sumFraction, List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ]
    exact (h 0).add (ih fun i => h i.succ)

theorem represents_term (q : ℚ) (v : ℤ) :
    Represents (q.num * v, Int.ofNat q.den) (q * v) := by
  refine ⟨by change (0:ℤ) < (q.den:ℤ); exact_mod_cast q.den_pos, ?_⟩
  have hq : (q.num:ℚ) = q * q.den :=
    (div_eq_iff (by exact_mod_cast q.den_pos.ne')).mp (Rat.num_div_den q)
  change ((q.num * v : ℤ):ℚ) = q * v * ((q.den:ℤ):ℚ)
  rw [Int.cast_mul, Int.cast_natCast, hq]
  ring

variable (A : Spec.Basis m n)

/-- Sum of the squares of the row products, evaluated on integer coefficients. -/
def score (c : Spec.Coeff n) : Fraction :=
  sumFraction fun i => squareFraction (sumFraction fun j =>
    ((A i j).num * c j, Int.ofNat (A i j).den))

theorem score_spec (c : Spec.Coeff n) : Represents (score A c) (squared A 0 c) := by
  simp only [squared, Pi.zero_apply, sub_zero]
  exact represents_sum fun i => (represents_sum fun j => represents_term (A i j) (c j)).square

/-- Accept the boundary. The comparison is made after clearing a positive
denominator, using just integer operations and the original matrix fields. -/
def inside (u : ℕ) (c : Spec.Coeff n) : Bool :=
  let a := score A c
  let r := Int.ofNat (Nat.pow 2 u)
  decide (a.1 ≤ r * r * a.2)

theorem inside_iff_squared (u : ℕ) (c : Spec.Coeff n) :
    inside A u c = true ↔ squared A 0 c ≤ ((2:ℚ)^u)^2 := by
  have h := score_spec A c
  have pos : (0:ℚ) < (score A c).2 := by exact_mod_cast h.1
  change decide ((score A c).1 ≤ (↑(2^u:ℕ):ℤ) * ↑(2^u:ℕ) * (score A c).2) = true ↔ _
  rw [decide_eq_true_eq, ← Int.cast_le (R := ℚ), h.2, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_le_mul_iff_left₀ pos, sq]

theorem inside_iff (u : ℕ) (c : Spec.Coeff n) :
    inside A u c = true ↔ ‖point A c‖ ≤ (2:ℝ)^u := by
  rw [inside_iff_squared, ← sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 2^u),
    Isometry.point_norm_sq, ← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

/-- Replace an oversized coefficient by zero, keeping its position. -/
def clip (u : ℕ) (c : Spec.Coeff n) : Spec.Coeff n :=
  if inside A u c then c else fun _ => 0

theorem clip_of_le {u : ℕ} {c : Spec.Coeff n} (h : ‖point A c‖ ≤ (2:ℝ)^u) :
    clip A u c = c := ite_eq_left ((inside_iff A u c).mpr h)

theorem clip_of_gt {u : ℕ} {c : Spec.Coeff n} (h : (2:ℝ)^u < ‖point A c‖) :
    clip A u c = 0 := ite_eq_right (mt (inside_iff A u c).mp h.not_ge)

theorem clip_bound (u : ℕ) (c : Spec.Coeff n) : ‖point A (clip A u c)‖ ≤ (2:ℝ)^u := by
  rcases le_or_gt ‖point A c‖ ((2:ℝ)^u) with h | h
  · rwa [clip_of_le A h]
  · rw [clip_of_gt A h, Rect.point_zero, norm_zero]
    positivity

end CVPRelease.Moves
