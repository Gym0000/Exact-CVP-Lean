module

public import CVP.UniformRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite slot and output caps of Section 6

All projected calls use the original rank n to set the padding. The
list budget permits the projected repetition count even at the top.
This file counts slots, root records and moves. It does not implement
the dictionaries or assign a unit cost to a move.
-/

@[expose] public section
namespace CVP.Parameters
open Filter Asymptotics

def ell (n : ℕ) := Nat.clog 2 (2*n)
def padding (n : ℕ) := if n = 0 then 0 else (n-1) / ell n + 1
def maxDepth (n : ℕ) := 24 * ell n ^ 4
def extra (n : ℕ) := (2 * maxDepth n + 1) * maxDepth n + 5 * padding n

def slots (n m d j : ℕ) := (2*4^j)^j * 2^(m-d+padding n)
def records (n a d : ℕ) := 2^(a+19*d+4*padding n)
def moves (d : ℕ) := 2^(136*d)

theorem ell_pos {n : ℕ} (hn : 0 < n) : 0 < ell n :=
  Nat.clog_pos (by decide) (by omega)

theorem padding_eq (n : ℕ) : padding n = ⌈(n:ℝ) / ell n⌉₊ := by
  by_cases h : n = 0
  · simp [h,padding]
  have ep := ell_pos (Nat.pos_of_ne_zero h)
  have ep' : (0:ℝ) < ell n := by exact_mod_cast ep
  rw [padding,ite_eq_right h,eq_comm,Nat.ceil_eq_iff (Nat.succ_ne_zero ((n-1)/ell n)), Nat.succ_sub_one,
    lt_div_iff₀ ep',div_le_iff₀ ep']
  constructor
  · exact_mod_cast (show (n-1)/ell n * ell n < n from
      (Nat.div_mul_le_self (n-1) (ell n)).trans_lt (by omega))
  · exact_mod_cast (show n ≤ ((n-1)/ell n + 1) * ell n from by
      have e := Nat.lt_div_mul_add (a := n-1) ep
      rw [Nat.add_mul,one_mul]
      omega)

theorem ell_le {n : ℕ} (hn : 2 ≤ n) : (ell n:ℝ) ≤ 3 * Real.logb 2 n := by
  have en := ell_pos (show 0 < n by omega)
  have p : (2:ℝ)^(ell n - 1) < 2 * n := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (show 1 < 2*n by omega)
  have h := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) p
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have a := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) n2
  rw [Real.logb_self_eq_one (by norm_num)] at a
  rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num), Nat.cast_sub en,Nat.cast_one] at h
  linarith

theorem ell_pow_small (k : ℕ) :
    (fun n : ℕ => (ell n:ℝ)^k) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  have h := ((Real.isLittleO_pow_logb_id_atTop (b := 2) (n := k)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_left ((3:ℝ)^k)
  apply IsLittleO.of_bound
  intro ε he
  filter_upwards [eventually_ge_atTop 2, h.bound he] with n hn bound
  apply le_trans _ bound
  change ‖(ell n:ℝ)^k‖ ≤ ‖(3:ℝ)^k * Real.logb 2 n ^ k‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity), ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) (ell_le hn) k).trans (le_abs_self _)

theorem padding_small :
    (fun n : ℕ => (padding n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  apply IsLittleO.of_bound
  intro ε he
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt (half_pos he)
  let k := a+1
  have hk : 0 < k := by unfold k; omega
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have hk' : 1/(k:ℝ) < ε/2 := by simpa only [k,Nat.cast_add,Nat.cast_one] using ha
  filter_upwards [eventually_ge_atTop (2^k), eventually_ge_atTop k] with n hn nh
  have ep : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have en := hk.trans_le ep
  have le : (n:ℝ) / ell n ≤ n / (k:ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) kp (by exact_mod_cast ep)
  have one : (1:ℝ) ≤ n/(k:ℝ) := (one_le_div kp).mpr (by exact_mod_cast nh)
  have up := Nat.ceil_lt_add_one (show (0:ℝ) ≤ n / (ell n:ℝ) by positivity)
  have term := mul_le_mul_of_nonneg_left hk'.le (Nat.cast_nonneg n)
  rw [← mul_div_assoc,mul_one] at term
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,Nat.abs_cast,padding_eq]
  linarith only [le,one,up,term]

theorem extra_small :
    (fun n : ℕ => (extra n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  have h := (((ell_pow_small 8).const_mul_left 1152).add
    ((ell_pow_small 4).const_mul_left 24)).add (padding_small.const_mul_left 5)
  refine h.congr_left fun n => ?_
  simp only [extra,maxDepth,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem extra_rate : HasRate (fun n _ => 2^extra n) 0 := by
  refine HasRate.of_sublinear extra_small 1 0 (fun n L => ?_)
  simp only [zero_mul,zero_add,expTwo_nat,pow_zero,one_mul,mul_one,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,le_refl]

theorem slot_count (n m d j : ℕ) :
    slots n m d j = 2^((2*j+1)*j + (m-d+padding n)) := by
  rw [slots, show (4:ℕ) = 2^2 by decide, ← pow_mul,
    ← pow_succ', ← pow_mul, ← pow_add]

/-- The cost of the finite combinatorial inventory, including the extra
factor 2^ω of the projected trials, before per-operation costs. -/
theorem inventory {n m d a j : ℕ} (hj : j ≤ maxDepth n) :
    2^padding n * (slots n m d j + records n a d * moves d) ≤
      2^extra n * listWork m d a := by
  have he := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hj) 1) hj
  rw [slot_count, records, moves, listWork, mul_add, mul_add, ← pow_add,
    ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  unfold extra
  apply Nat.add_le_add <;> apply Nat.pow_le_pow_right (by decide) <;> omega

/-- A projected level pays for every point, including two different
points in the same parity class. -/
theorem projected_inventory {n m d j : ℕ} (hj : j ≤ maxDepth n) (hm : m ≤ n-16*d) :
    2^padding n * (slots n m 0 j + records n m 0 * moves 0) ≤
      2^extra n * (2*2^(n-d)) := by
  refine (inventory hj).trans (Nat.mul_le_mul_left _ ?_)
  simp only [listWork,Nat.sub_zero,mul_zero,add_zero,two_mul]
  have h : 2^m ≤ (2:ℕ)^(n-d) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.add_le_add h h

end CVP.Parameters
