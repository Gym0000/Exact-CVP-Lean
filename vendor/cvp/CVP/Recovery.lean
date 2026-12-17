module

public import CVP.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovery of an inner point with a finite pass limit

The same table is used throughout. The convergence proof uses the actual
rational input denominator, not a lower bound supplied by an SVP solver.
The extra pass at the end is the stationarity test of the algorithm.
-/

public section
namespace CVP.FixedMoves

open CVPBase.Distance MoveGeometry

variable {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ}
    {us : List (Fin n → ℤ)} {c a : Fin n → ℤ} {R : ℝ}

/-- An inner point is already a minimum in its parity class. -/
theorem inner_stationary (us : List (Fin n → ℤ))
    (hcell : Cell (lattice B) (3/2) (residual B t a)) : advance B t us a = a := by
  apply (stationary_iff_min ..).mpr
  intro u _
  have hneg : -(-point B u) ∈ lattice B := by
    rw [neg_neg]
    exact ⟨u, rfl⟩
  have h := inner_margin hcell hneg
  rw [smul_neg, ← sub_eq_add_neg, ← residual_move, norm_residual_sq, norm_residual_sq] at h
  exact_mod_cast sub_nonneg.mp ((sq_nonneg _).trans h)

/-- Every iterate, including after an early stop, remains in the same
parity class with a geometrically shrinking displacement. -/
theorem walk_contraction (hcov : Covers B us R)
    (hcell : Cell (lattice B) (3/2) (residual B t a))
    {v : Ambient m} (hv : v ∈ lattice B)
    (hstart : residual B t c = residual B t a + (2 : ℝ) • v) (hsmall : ‖v‖^2 ≤ R)
    (k : ℕ) :
    ∃ v' ∈ lattice B,
      residual B t (walk B t us c k) = residual B t a + (2 : ℝ) • v' ∧
      ‖v'‖^2 ≤ (3/4 : ℝ)^k * ‖v‖^2 := by
  induction k with
  | zero => exact ⟨v, hv, hstart, by simp⟩
  | succ k ih =>
    obtain ⟨_, ⟨u, rfl⟩, he, hd⟩ := ih
    let b := walk B t us c k
    let z := chosen B t us b
    have hw : ‖point B u‖ ^ 2 ≤ R :=
      hd.trans ((mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
        (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))).trans hsmall)
    have stepEq : residual B t (advance B t us b) =
        residual B t a + (2 : ℝ) • point B (u - z) := by
      change residual B t (move b z) = _
      rw [residual_move, show residual B t b = _ from he, point_sub, smul_sub, add_sub_assoc]
    rw [walk_succ]
    refine ⟨_, ⟨u - z, rfl⟩, stepEq, ?_⟩
    have hm := best_vector B t us b
    rw [stepEq, show residual B t b = _ from he] at hm
    have hneg : -point B (u-z) ∈ lattice B := ⟨-(u-z), point_neg B _⟩
    have step := contraction (hcov (point B u) ⟨u, rfl⟩ hw) hcell hneg hm
    rw [pow_succ' (3/4 : ℝ) k, mul_assoc]
    exact step.trans (mul_le_mul_of_nonneg_left hd (by norm_num))

/-- A successful hit is recovered as its original *coefficient vector*.
The hypothesis on the pass count involves only the input and the scale. -/
theorem recover_inner (hB : LinearIndependent ℚ B.col)
    (hcov : Covers B us R) (hcell : Cell (lattice B) (3/2) (residual B t a))
    {v : Ambient m} (hv : v ∈ lattice B)
    (hstart : residual B t c = residual B t a + (2 : ℝ) • v) (hsmall : ‖v‖^2 ≤ R)
    {k : ℕ} (hcap : (3/4 : ℝ)^k * R < 1 / (denominator B 0 : ℝ)^2) :
    (correct B t us (k+1) c).1 = some a := by
  obtain ⟨w, hw, he, hd⟩ := walk_contraction hcov hcell hv hstart hsmall k
  have zero : w = 0 := by
    by_contra hn
    exact (not_lt_of_ge (lattice_gap B hw hn)) <|
      (hd.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))).trans_lt hcap
  rw [zero, smul_zero, add_zero] at he
  have hit := residual_injective B t hB he
  rw [correct_last, hit, ite_eq_left ((stationary_iff ..).mp (inner_stationary us hcell))]

/-- Squared grid widths, indexed from zero. -/
noncomputable def grid (q n j : ℕ) : ℝ :=
  (1 / ((q : ℝ) * (n : ℝ)^3)^2) * (1 + 1 / (n : ℝ))^j

/-- A grid of J+1 rows gives J contraction steps and one final test.
The proof only needs the selected width to be at most the last width. -/
theorem grid_cap {q n J : ℕ} (hq : 0 < q) (hn : 3 ≤ n)
    {s2 d κ : ℝ} (hs : s2 ≤ grid q n J) (hd0 : 0 ≤ d) (hd : d ≤ n) (hκ : 4 ≤ κ) :
    (3/4 : ℝ)^J * (9*d*s2/κ) < 1 / (q : ℝ)^2 := by
  have qpos : 0 < (q : ℝ) := by positivity
  have nmin : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have npos : 0 < (n : ℝ) := by linarith
  have kp : 0 < κ := by linarith
  have small : (3/4 : ℝ) * (1+1/(n : ℝ)) ≤ 1 := by
    have h : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) nmin
    linarith
  have cap : (3/4 : ℝ)^J * s2 ≤ 1 / ((q : ℝ) * (n : ℝ)^3)^2 := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (3/4 : ℝ)^J)).trans ?_
    rw [grid, mul_left_comm, ← mul_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) small)
  have nd : (3 : ℝ)^5 ≤ (n : ℝ)^5 := pow_le_pow_left₀ (by norm_num) nmin _
  have big : 9*d < κ * (n : ℝ)^6 := by
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_right nd npos.le
    have h' := mul_le_mul_of_nonneg_right hκ (by positivity : 0 ≤ (n : ℝ)^5 * n)
    linarith
  calc
    _ = (9*d/κ) * ((3/4 : ℝ)^J * s2) := by ring
    _ ≤ (9*d/κ) * (1 / ((q : ℝ) * (n : ℝ)^3)^2) :=
      mul_le_mul_of_nonneg_left cap (by positivity)
    _ = (9*d / (κ * (n : ℝ)^6)) * (1 / (q : ℝ)^2) := by ring
    _ < _ := mul_lt_of_lt_one_left (by positivity) ((div_lt_one (by positivity)).mpr big)

/-- The finite, deterministic part of the recovery claim on page 7.
An input hit has the form `a + 2u` in the original coordinates. Neither a
closest-vector witness nor the radius is passed to the algorithm. -/
theorem recover_grid (hB : LinearIndependent ℚ B.col) (hn : 3 ≤ n)
    {s2 d κ : ℝ} {J : ℕ} (hs : s2 ≤ grid (denominator B 0) n J)
    (hd0 : 0 ≤ d) (hd : d ≤ n) (hκ : 4 ≤ κ)
    (hcov : Covers B us (9*d*s2/κ))
    (hcell : Cell (lattice B) (3/2) (residual B t a))
    (u : Fin n → ℤ) (hsmall : ‖point B u‖^2 ≤ 9*d*s2/κ) :
    (correct B t us (J+1) (a + 2 • u)).1 = some a := by
  have hstart : residual B t (a + 2 • u) = residual B t a + (2 : ℝ) • point B u := by
    have he : a + 2 • u = move a (-u) := by
      funext i
      simp [move, two_mul]
      omega
    rw [he, residual_move, point_neg, smul_neg, sub_neg_eq_add]
  exact recover_inner hB hcov hcell ⟨u, rfl⟩ hstart hsmall
    (grid_cap (denominator_pos B 0) hn hs hd0 hd hκ)

end CVP.FixedMoves
