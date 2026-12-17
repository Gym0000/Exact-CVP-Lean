import ExactCVP.ReleaseGaussRAMText

/-!
# One polynomial word bound

Write `t = w+h`. A quadratic budget covers both Machin words, their
products with the rational input, the counters and the dyadic scale.
The quadratic expansion estimate at that budget gives a quartic bound
on the whole computation, including the last multiply and addition.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series

/-- These are the mathematical values of cells 200 and 201 after setup. -/
def scaledNum (h : ℕ) (x : ℤ) : ℤ := x * (piRatio (precision h)).1
def scaledDen (h : ℕ) (y : ℤ) : ℤ := y * (piRatio (precision h)).2

def argWidth (t : ℕ) : ℕ := 4096 * Nat.pow (2*t+8) 2 + 10*(t+1)

/-- The common magnitude width, a polynomial in the single variable `w+h`. -/
def width (t : ℕ) : ℕ := argWidth t + Nat.pow (argWidth t + 10*(t+1) + 2) 2 + 1

theorem width_eq (t : ℕ) :
    width t = 4096 * (2*t+8)^2 + 10*(t+1) +
      (4096 * (2*t+8)^2 + 20*(t+1) + 2)^2 + 1 := by
  change 4096 * (2*t+8)^2 + 10*(t+1) +
    (4096 * (2*t+8)^2 + 10*(t+1) + 10*(t+1) + 2)^2 + 1 = _
  rw [Nat.add_assoc (4096 * (2*t+8)^2) (10*(t+1)) (10*(t+1)),
    show 10*(t+1) + 10*(t+1) = 20*(t+1) by omega]

/-- A fixed register window with no heap allocation. -/
def window (t : ℕ) : Window := ExpLoop.window (width t)

theorem window_room (t : ℕ) : ctl < (window t).hi := ExpLoop.window_room _
theorem window_width (t : ℕ) : width t ≤ ((window t).env 0).width := ExpLoop.window_width _

theorem argWidth_le (t : ℕ) : argWidth t ≤ width t := by unfold width; omega

theorem small_le (t : ℕ) : 10*(t+1) ≤ argWidth t := Nat.le_add_left ..

theorem pi_le (w h : ℕ) : AtanLoop.piWidth (precision h) ≤ argWidth (w+h) := by
  rw [AtanLoop.piWidth_eq, precision, argWidth]
  have e : 27 * (2 * (2*h+6) + 4)^2 = 108 * (2*h+8)^2 := by ring
  rw [e]
  exact le_trans (Nat.mul_le_mul (by decide : 108 ≤ 4096)
    (Nat.pow_le_pow_left (by omega : 2*h+8 ≤ 2*(w+h)+8) 2)) (Nat.le_add_right ..)

theorem pair_le (w h : ℕ) :
    w + AtanProof.registerBudget (precision h) ≤ argWidth (w+h) := by
  rw [AtanProof.registerBudget_eq, precision, argWidth, Nat.add_comm w]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)

theorem nat_bits (n : ℕ) : bits (n : ℤ) ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem pow_bits (n : ℕ) : bits ((2 : ℤ)^n) = n+1 := by
  change ((2 : ℤ)^n).natAbs.size = _
  rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, Nat.size_pow]

variable {x y u v : ℤ} {h k w b : ℕ}

/-- No sign assumptions are needed to bound the signed comparison. -/
theorem guard_bits (h : ℕ) (bx : bits x ≤ w) (by' : bits y ≤ w) :
    bits ((h : ℤ)*y - x) ≤ argWidth (w+h) := by
  have p := AtanLoop.product_bits (nat_bits h) by'
  exact (bits_sub_bound _ _ p (bx.trans (Nat.le_add_left ..))).trans
    (by have := small_le (w+h); omega)

theorem of_signed {z : ℤ} (hb : AtanProof.signedBits z ≤ b) : bits z ≤ b := by
  rw [AtanProof.signedBits_eq] at hb
  exact le_trans (Nat.le_succ _) hb

/-- Both words are supplied by the same certified Machin fraction. -/
theorem pair_bits (w h : ℕ) :
    bits (piRatio (precision h)).1 ≤ argWidth (w+h) ∧
    bits (piRatio (precision h)).2 ≤ argWidth (w+h) := by
  have cert := AtanProof.piRatio_spec (precision h)
  have le := (Nat.le_add_left ..).trans (pair_le w h)
  exact ⟨(of_signed cert.num_bits).trans le, (of_signed cert.den_bits).trans le⟩

theorem scaled_sign (h : ℕ) (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ scaledNum h x ∧ 0 < scaledDen h y := by
  have cert := AtanProof.piRatio_spec (precision h)
  exact ⟨mul_nonneg hx cert.num_pos.le, mul_pos hy cert.den_pos⟩

theorem input_bits (h : ℕ) (bx : bits x ≤ w) (by' : bits y ≤ w) :
    ExpLoop.InputBits (argWidth (w+h)) (scaledNum h x) (scaledDen h y) (terms h) h := by
  have cert := AtanProof.piRatio_spec (precision h)
  have small := small_le (w+h)
  refine ⟨(AtanLoop.product_bits bx (of_signed cert.num_bits)).trans (pair_le w h),
    (AtanLoop.product_bits by' (of_signed cert.den_bits)).trans (pair_le w h),
    (nat_bits _).trans ?_, ?_⟩
  · unfold terms
    omega
  · rw [ExpLoop.scale_bits]
    omega

/-- Bridge the mathematical loop estimate to every physical field at
every prefix. This also covers `k = 0`. -/
theorem series_bound (a : ExpLoop.InputBits b u v k h) :
    ExpLoop.SeriesBound ((b + k + 2)^2) u v k := by
  have fit := Expansion.loop_poly (w := b) (u := u) (v := v) a.numerator a.denominator k
  intro i hi
  have f := fit.state i hi
  exact ⟨f.num, f.den, f.power, f.index⟩

theorem exp_le (w h : ℕ) :
    argWidth (w+h) + (argWidth (w+h) + terms h + 2)^2 + 1 ≤ width (w+h) := by
  unfold width terms
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.pow_le_pow_left (by omega) 2)) le_rfl

end CVPRelease.GaussRAM
