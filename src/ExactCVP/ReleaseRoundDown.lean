import ExactCVP.ReleaseSquareBridge

/-!
# Rational downward square roots with an explicit relative tolerance

Multiply by a scale of twice the inverse tolerance, after clearing one
denominator. The integer square root loses at most twice its value in
squared units. No approximation of an irrational appears in the output.
-/
namespace CVPRelease.RoundDown

/-- The three inputs are a positive numerator and denominator, and the
reciprocal of the requested relative error in the squared norm. -/
def data (a b u : ℕ) : ℕ × ℕ :=
  let s := 2*u
  (Nat.sqrt (a*b*(s*s)), b*s)

theorem arithmetic {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    let (x,y) := data a b u
    0 < x ∧ 0 < y ∧ b*x^2 ≤ a*y^2 ∧ u*(a*y^2) ≤ (u+1)*(b*x^2) := by
  let s := 2*u
  let r := a*b*(s*s)
  let x := Nat.sqrt r
  have low : s ≤ x := Nat.le_sqrt.mpr (Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb))
  have above : x*x ≤ r := Nat.sqrt_le r
  have gap : r ≤ x*x+x+x := Nat.sqrt_le_add r
  have save : u*r ≤ (u+1)*(x*x) := by
    calc
      _ ≤ u*(x*x+x+x) := Nat.mul_le_mul_left _ gap
      _ = u*(x*x)+s*x := by unfold s; ring
      _ ≤ u*(x*x)+x*x := Nat.add_le_add_left (Nat.mul_le_mul_right _ low) _
      _ = _ := by ring
  have eq : a*(b*s)^2 = b*r := by unfold r; ring
  change 0 < x ∧ 0 < b*s ∧ b*x^2 ≤ a*(b*s)^2 ∧ u*(a*(b*s)^2) ≤ (u+1)*(b*x^2)
  have hs : 0 < s := by unfold s; positivity
  rw [eq,pow_two]
  refine ⟨hs.trans_le low, Nat.mul_pos hb hs, Nat.mul_le_mul_left _ above, ?_⟩
  rw [mul_left_comm u, mul_left_comm (u+1)]
  exact Nat.mul_le_mul_left _ save

def root (a b u : ℕ) : ℚ :=
  (data a b u).1 / ((data a b u).2 : ℚ)

theorem relative {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    0 < root a b u ∧ (1 - 1/(u:ℚ)) * (a/(b:ℚ)) ≤ root a b u ^ 2 ∧
      root a b u ^ 2 ≤ a/(b:ℚ) := by
  obtain ⟨hx,hy,top,bot⟩ := arithmetic ha hb hu
  let x := (data a b u).1
  let y := (data a b u).2
  have X : 0 < (x:ℚ) := by exact_mod_cast (show 0 < x from hx)
  have Y : 0 < (y:ℚ) := by exact_mod_cast (show 0 < y from hy)
  have B : 0 < (b:ℚ) := by positivity
  have U : 0 < (u:ℚ) := by positivity
  have upper : (b:ℚ)*x^2 ≤ (a:ℚ)*y^2 := by exact_mod_cast (show b*x^2 ≤ a*y^2 from top)
  have lower : (u:ℚ)*(a*y^2) ≤ (u+1:ℚ)*(b*x^2) := by
    exact_mod_cast (show u*(a*y^2) ≤ (u+1)*(b*x^2) from bot)
  change 0 < (x:ℚ)/y ∧ _ ≤ ((x:ℚ)/y)^2 ∧ ((x:ℚ)/y)^2 ≤ _
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    linarith only [lower,upper]
  · field_simp
    linarith only [upper]

/-- The numerator and denominator are controlled before reduction. -/
theorem storage (a b u : ℕ) :
    (data a b u).1 ≤ a*b*((2*u)*(2*u)) ∧ (data a b u).2 = b*(2*u) :=
  ⟨Nat.sqrt_le_self _, rfl⟩

end CVPRelease.RoundDown

namespace CVPRelease.RoundDown
open CVPBase.Distance

/-- Only the pair of naturals is a data path. Its quotient is mathematical. -/
def words (d : ℚ) (M : ℕ) := data d.num.natAbs d.den (M+2)

def value (d : ℚ) (M : ℕ) := (words d M).1 / ((words d M).2 : ℚ)

theorem rational {d : ℚ} (hd : 0 < d) (M : ℕ) :
    0 < value d M ∧ (1 - 1/((M:ℚ)+2)) * d ≤ (value d M)^2 ∧
      (value d M)^2 ≤ d := by
  have hn := Rat.num_pos.mpr hd
  have h : (d.num.natAbs:ℚ)/(d.den:ℚ) = d := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hn, Rat.num_div_den]
  have ok := relative (a:=d.num.natAbs) (u:=M+2) (by omega) d.den_pos (by omega)
  rw [h, Nat.cast_add, Nat.cast_ofNat] at ok
  exact ok

theorem factor {m n : ℕ} (B : Spec.Basis m n) (z₀ : Spec.Coeff n)
    {d : ℚ} (hd : 0 < d) :
    let a := value d (key B 0 z₀).natAbs
    0 < a ∧ (1 - SquareBridge.tolerance B z₀) * d ≤ a^2 ∧ a^2 ≤ d :=
  rational hd _

end CVPRelease.RoundDown
