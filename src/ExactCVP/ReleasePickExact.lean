import ExactCVP.ReleaseShortRank
import CVP.RankGap
import CVP.TreeInventory

/-!
# Exact arithmetic for the projection window

The executable operations take and return rationals. Internally they use natural
numerators for nonnegative data. For a scale with denominator d, comparing a
squared length x to an integer multiple of 1/d amounts to comparing ⌈dx⌉ to
an integer. This lets the original short-prefix scan work without a common
denominator for the entire input.
-/

namespace CVPRelease.Pick

open ShortRank

/-- Reduce a nonnegative fraction. The checked constructor keeps the program
independent of the proof dependencies of rational division. A zero denominator
returns zero. For a positive denominator both checks always succeed. -/
def fraction (a b : ℕ) : ℚ :=
  let g := Nat.gcd a b
  let u := a / g
  let d := b / g
  if hd : d = 0 then ⟨0, 1, by decide, by decide⟩
  else if hc : Nat.gcd u d = 1 then ⟨Int.ofNat u, d, hd, hc⟩
  else ⟨0, 1, by decide, by decide⟩

theorem fraction_eq (a b : ℕ) (hb : 0 < b) :
    fraction a b = (a : ℚ) / b := by
  have hg := Nat.gcd_pos_of_pos_right a hb
  have hd := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hc : Nat.gcd (a / a.gcd b) (b / a.gcd b) = 1 := Nat.coprime_div_gcd_div_gcd hg
  conv => lhs; rw [← Rat.num_div_den (fraction a b)]
  simp only [fraction, dite_eq_right hd.ne', dite_eq_left hc]
  change ((↑(a / a.gcd b) : ℤ) : ℚ) / _ = _
  rw [Int.cast_natCast]
  have ha' : (↑(a / a.gcd b) : ℚ) * ↑(a.gcd b) = a := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb' : (↑(b / a.gcd b) : ℚ) * ↑(a.gcd b) = b := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  rw [← mul_div_mul_right _ _ (by exact_mod_cast hg.ne' : (↑(a.gcd b) : ℚ) ≠ 0), ha', hb']

theorem nonneg_fraction (x : ℚ) (hx : 0 ≤ x) :
    (x.num.toNat : ℚ) / x.den = x := by
  have h : (x.num.toNat : ℚ) = x.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  rw [h, Rat.num_div_den]

/-- Multiply a nonnegative squared length by a natural ratio. -/
def rescale (x : ℚ) (a b : ℕ) : ℚ :=
  fraction (x.num.toNat * a) (x.den * b)

theorem rescale_eq {x : ℚ} (hx : 0 ≤ x) (a b : ℕ) (hb : 0 < b) :
    rescale x a b = x * a / b := by
  rw [rescale, fraction_eq _ _ (Nat.mul_pos x.den_pos hb), Nat.cast_mul, Nat.cast_mul,
    ← div_div, mul_div_right_comm, nonneg_fraction x hx]

/-- Round upward only after multiplying by the denominator of the scale. -/
def scaledCeil (x : ℚ) (d : ℕ) : ℕ := (x.num.toNat * d + (x.den - 1)) / x.den

theorem scaledCeil_le_iff (x : ℚ) (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) (t : ℕ) :
    scaledCeil x d ≤ t ↔ x ≤ (t : ℚ) / d := by
  have hp := x.den_pos
  rw [scaledCeil, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
  have h : x.num.toNat * d + (x.den - 1) < t * x.den + x.den ↔
      x.num.toNat * d ≤ t * x.den := by omega
  rw [h]
  conv => rhs; lhs; rw [← nonneg_fraction x hx]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

/- The usual semiring dictionary for ℕ uses propositional extensionality.
Supply the same arithmetic with elementary proofs to the generic scan. -/
private theorem natAssoc (a b c : ℕ) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact (congrArg (· + a * b) ih).trans (Nat.left_distrib a (b * c) b).symm

@[instance_reducible]
private def scanSemiring : Semiring ℕ where
  add := Nat.add
  zero := 0
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  nsmul := Nat.mul
  nsmul_zero := Nat.zero_mul
  nsmul_succ := fun n x => Nat.succ_mul n x
  add_comm := Nat.add_comm
  one := 1
  mul := Nat.mul
  mul_assoc := natAssoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun n x => Nat.pow x n
  npow_zero := Nat.pow_zero
  npow_succ := fun n x => Nat.pow_succ x n
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.left_distrib
  right_distrib := fun a b c => (Nat.mul_comm (a + b) c).trans ((Nat.left_distrib c a b).trans
    (congrArg₂ Nat.add (Nat.mul_comm c a) (Nat.mul_comm c b)))
  natCast := id
  natCast_zero := rfl
  natCast_succ := fun _ => rfl

variable {m : ℕ} (xs : Fin m → ℚ) (budget : ℕ) (sSq : ℚ)

/-- The executable `shortPrefix` call on denominator-cleared squared data. -/
def scan : Fin (m + 1) :=
  @shortPrefix m ℕ scanSemiring _ _ (fun j => scaledCeil (xs j) sSq.den) budget sSq.num.toNat

/-- The integer comparison is exact even at equality. -/
theorem scan_eq_shortPrefix (hx : ∀ j, 0 ≤ xs j) (hs : 0 ≤ sSq) :
    scan xs budget sSq = shortPrefix xs budget sSq := by
  change squaredPrefix (fun j => scaledCeil (xs j) sSq.den)
    ((budget + budget) ^ 2 * sSq.num.toNat) = _
  apply squaredPrefix_congr
  intro i
  rw [scaledCeil_le_iff _ (hx i) sSq.den_pos]
  push_cast
  rw [mul_div_assoc, nonneg_fraction sSq hs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- Exact squared GS data are automatically nonnegative. -/
theorem lengths_nonneg (hx : ∀ j, (xs j : ℝ) = gsSquared B j) (j : Fin m) :
    0 ≤ xs j := by
  rw [← Rat.cast_nonneg (K := ℝ), hx, gsSquared, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem scan_eq_gsPrefix {s : ℝ} (hx : ∀ j, (xs j : ℝ) = gsSquared B j)
    (hsq : (sSq : ℝ) = s ^ 2) :
    scan xs budget sSq = gsPrefix B ((budget : ℝ) * s) := by
  have hs : 0 ≤ sSq := Rat.cast_nonneg (K := ℝ) |>.mp (hsq.symm ▸ sq_nonneg s)
  rw [scan_eq_shortPrefix xs budget sSq (lengths_nonneg xs B hx) hs]
  exact shortPrefix_eq_gsPrefix B (Rat.castHom ℝ) Rat.cast_strictMono xs budget sSq hx hsq

end CVPRelease.Pick
