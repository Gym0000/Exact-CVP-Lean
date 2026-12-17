module

public import CVP.TotalBudget
public import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform rate accounting for the fixed CVP schedule

The polynomial degree is fixed before the arbitrary slack. Constants may
depend on the slack. Both the rank and the input length are quantified
after the constants. The small-rank branch may use a different method.
-/

@[expose] public section
noncomputable section
namespace CVP.Parameters

open Filter Asymptotics

abbrev Cost := ℕ → ℕ → ℕ

/-- The first argument is the original rank. The second is the bit length. -/
def HasRate (f : Cost) (r : ℝ) : Prop :=
  ∃ k : ℕ, ∀ η : ℝ, 0 < η → ∃ C : ℕ, 0 < C ∧ ∀ n L : ℕ,
    (f n L : ℝ) ≤ C * expTwo ((r+η)*n) * ((L:ℝ)+1)^k

variable {f g : Cost} {r s : ℝ} {ρ δ : ℝ} {c : Schedule}

theorem expTwo_unit {x : ℝ} (hx : 0 ≤ x) : 1 ≤ expTwo x :=
  Real.one_le_rpow (by norm_num) hx

theorem HasRate.mono (hg : HasRate g r) (le : ∀ n L, f n L ≤ g n L) : HasRate f r := by
  obtain ⟨k,h⟩ := hg
  refine ⟨k,fun η he => ?_⟩
  obtain ⟨C,hC,u⟩ := h η he
  exact ⟨C,hC,fun n L => (Nat.cast_le.mpr (le n L)).trans (u n L)⟩

theorem HasRate.raise (hf : HasRate f r) (hrs : r ≤ s) : HasRate f s := by
  obtain ⟨k,h⟩ := hf
  refine ⟨k,fun η he => ?_⟩
  obtain ⟨C,hC,u⟩ := h η he
  refine ⟨C,hC,fun n L => (u n L).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (expTwo_le (mul_le_mul_of_nonneg_right (add_le_add_left hrs η) (Nat.cast_nonneg n)))
    (Nat.cast_nonneg C)) (by positivity)

theorem HasRate.add (hf : HasRate f r) (hg : HasRate g r) :
    HasRate (fun n L => f n L + g n L) r := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨j,h'⟩ := hg
  refine ⟨max k j,fun η he => ?_⟩
  obtain ⟨C,hC,u⟩ := h η he
  obtain ⟨D,hD,v⟩ := h' η he
  refine ⟨C+D, by omega, fun n L => ?_⟩
  have hn := expTwo_pos ((r+η)*n)
  have hl : 1 ≤ (L:ℝ)+1 := by simp
  rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact add_le_add
    ((u n L).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (le_max_left k j)) (by positivity)))
    ((v n L).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (le_max_right k j)) (by positivity)))

theorem HasRate.mul (hf : HasRate f r) (hg : HasRate g s) :
    HasRate (fun n L => f n L * g n L) (r+s) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨j,h'⟩ := hg
  refine ⟨k+j,fun η he => ?_⟩
  obtain ⟨C,hC,u⟩ := h (η/2) (half_pos he)
  obtain ⟨D,hD,v⟩ := h' (η/2) (half_pos he)
  refine ⟨C*D, Nat.mul_pos hC hD, fun n L => ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, pow_add,
    show (r+s+η)*n = (r+η/2)*n+(s+η/2)*n by ring, expTwo_add]
  have := expTwo_pos ((r+η/2)*n)
  exact (mul_le_mul (u n L) (v n L) (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

theorem HasRate.poly (C k : ℕ) (h : ∀ n L, f n L ≤ C * (L+1)^k) :
    HasRate f 0 := by
  refine ⟨k, fun η he => ⟨C+1, Nat.succ_pos _, fun n L => ?_⟩⟩
  have hn : 1 ≤ expTwo ((0+η)*n) := expTwo_unit (by positivity)
  have t : (f n L:ℝ) ≤ C*((L:ℝ)+1)^k := by exact_mod_cast h n L
  exact t.trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (Nat.le_succ C)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hn)) (by positivity))

theorem constant_one : HasRate (fun _ _ => 1) 0 :=
  HasRate.poly 1 0 (by simp)

/-- Absorb all exceptional ranks into one integer constant. No dependence
on L or on a particular path is permitted for the exponent error. -/
theorem sublinear {u : ℕ → ℝ} (hu : u =o[atTop] (fun n : ℕ => (n:ℝ)))
    {η : ℝ} (he : 0 < η) :
    ∃ C : ℕ, 0 < C ∧ ∀ n, expTwo (u n) ≤ C * expTwo (η*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.bound he)
  let C := (∑ i ∈ Finset.range N, ⌈expTwo (u i)⌉₊) + 1
  have hc : 1 ≤ (C:ℝ) := by exact_mod_cast Nat.succ_pos _
  refine ⟨C, Nat.succ_pos _, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have h := hN n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at h
    exact (expTwo_le ((le_abs_self _).trans h)).trans
      (le_mul_of_one_le_left (expTwo_pos _).le hc)
  · have hi : ⌈expTwo (u n)⌉₊ ≤ C :=
      (Finset.single_le_sum (f := fun i => ⌈expTwo (u i)⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (lt_of_not_ge hn))).trans
          (Nat.le_succ _)
    exact (Nat.ceil_le.mp hi).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (expTwo_unit (by positivity)))

theorem HasRate.of_sublinear {u : ℕ → ℝ} (hu : u =o[atTop] (fun n : ℕ => (n:ℝ)))
    (A k : ℕ) (h : ∀ n L, (f n L:ℝ) ≤ A * expTwo (r*n+u n) * ((L:ℝ)+1)^k) :
    HasRate f r := by
  refine ⟨k, fun η he => ?_⟩
  obtain ⟨C,hC,uC⟩ := sublinear hu he
  refine ⟨(A+1)*C, by positivity,fun n L => (h n L).trans ?_⟩
  rw [Nat.cast_mul, add_mul r, expTwo_add, expTwo_add]
  have nn := expTwo_pos (r*n)
  have np := expTwo_pos (u n)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((A+1:ℕ):ℝ) * (expTwo (r*n) * (C * expTwo (η*n))) :=
      mul_le_mul (by exact_mod_cast Nat.le_succ A) (mul_le_mul_of_nonneg_left (uC n) nn.le)
        (mul_nonneg nn.le np.le) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem Fits.work_rate (h : Fits c ρ δ) :
    HasRate (fun n _ => work c n) (1-alpha c) := by
  refine ⟨0, fun η he => ⟨18, by decide, fun n _ => ?_⟩⟩
  rw [pow_zero,mul_one,Nat.cast_ofNat]
  refine (h.total n).trans (mul_le_mul_of_nonneg_left (expTwo_le ?_) (by norm_num))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (Nat.cast_nonneg _)

/-- All grid pairs and all repetitions. The multipliers may have unrelated
polynomial degrees and unrelated uniform sublinear exponent errors. -/
theorem Fits.schedule_rate (h : Fits c ρ δ) {grids reps overhead : Cost}
    (hg : HasRate grids 0) (hr : HasRate reps 0) (hu : HasRate overhead 0) :
    HasRate (fun n L => Parameters.budget c n (grids n L) (reps n L) (overhead n L)) (1-alpha c) := by
  have step := ((((hg.add constant_one).mul (hr.add constant_one)).mul hu).mul h.work_rate)
  rw [zero_add,zero_add,zero_add] at step
  exact step.mono (fun _ _ => budget_le ..)

/-- Explicit separation between the saving and the rank-independent
polynomial. A later machine consumer can use the ceiling as observation fuel. -/
theorem HasRate.uniform (hf : HasRate f r) :
    ∃ k : ℕ, ∀ η : ℚ, 0 < η → ∃ C : ℕ, 0 < C ∧ ∀ n L,
      f n L ≤ ⌈(C:ℝ) * expTwo ((r+(η:ℝ))*n) * ((L:ℝ)+1)^k⌉₊ := by
  obtain ⟨k,h⟩ := hf
  refine ⟨k,fun η hη => ?_⟩
  obtain ⟨C,hC,u⟩ := h η (by exact_mod_cast hη)
  refine ⟨C,hC,fun n L => ?_⟩
  exact Nat.cast_le (α := ℝ) |>.mp ((u n L).trans (Nat.le_ceil _))

end CVP.Parameters
