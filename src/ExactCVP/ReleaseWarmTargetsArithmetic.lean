import ExactCVP.ReleaseActualTags
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseOutStream
import RSA.RAM.Lib.Scalar.Normalize

/-!
# Integer arithmetic of the warm targets

The fold keeps the negative selected sum as an unreduced signed numerator
over a positive denominator. Each column contributes one denominator factor,
even when its bit is false. Only the two completed results are reduced.
-/

namespace CVPRelease.WarmTargets

open Spec ActualTags LinftySVP.Algorithm

open LinftySVP.Algorithm renaming bits → wordBits

variable {m n k b : ℕ}

/-- The input width is a bound on each of the two integer fields separately. -/
def Fits (b : ℕ) (q : ℚ) : Prop := wordBits q.num ≤ b ∧ wordBits (q.den : ℤ) ≤ b

def accBits (k b : ℕ) := 1 + k * (b + 2)

def halfBits (n b : ℕ) := accBits n b + 1

def width (n b : ℕ) := halfBits n b + b + 1

theorem acc_succ (k b : ℕ) : accBits (k+1) b = accBits k b + b + 2 := by
  rw [accBits, accBits, Nat.succ_mul]
  omega

theorem acc_mono (h : k ≤ n) (b : ℕ) : accBits k b ≤ accBits n b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem width_eq (n b : ℕ) : width n b = (n+1)*(b+2)+1 := by
  unfold width halfBits accBits
  ring

/-- The indices are taken from the original, ordered matrix row. -/
noncomputable def selected (a : Fin n → ℚ) (w : Fin n → Bool) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), a j * (bitLift w j : ℚ)

theorem selected_zero (a : Fin n → ℚ) (w : Fin n → Bool) : selected a w 0 = 0 := by
  simp [selected]

theorem selected_step (a : Fin n → ℚ) (w : Fin n → Bool) (i : Fin n) :
    selected a w (i.val+1) = selected a w i.val + a i * (bitLift w i : ℚ) := by
  have split : Finset.univ.filter (fun j : Fin n => j.val < i.val+1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold selected
  rw [split, Finset.sum_insert (by simp), add_comm]

theorem selected_all (B : Basis m n) (w : Fin n → Bool) (i : Fin m) :
    selected (B i) w n = B.mulVec (fun j => (bitLift w j : ℚ)) i := by
  simp [selected, Matrix.mulVec, dotProduct]

theorem queries_row (B : Basis m n) (t : Fin m → ℚ) (w : Fin n → Bool) (i : Fin m) :
    (queries B t w).1 i = t i + (-selected (B i) w n / 2) ∧
    (queries B t w).2 i = -selected (B i) w n / 2 := by
  rw [queries_eq, selected_all]
  simp [Twice.shifted, sub_eq_add_neg, neg_div]

theorem decode (w : Fin n → Bool) (i : Fin n) : Pilot.B.tag (w i) - 1 = bitLift w i := by
  unfold bitLift
  cases w i <;> rfl

theorem digit_bits (w : Fin n → Bool) (i : Fin n) : wordBits (bitLift w i) ≤ 1 := by
  rcases bitLift_binary w i with h | h <;> rw [h] <;> decide

/-- Representation invariant for the two live accumulator words. -/
structure Acc (b k : ℕ) (s : ℚ) (x y : ℤ) : Prop where
  pos : 0 < y
  value : (x : ℚ) / (y : ℚ) = -s
  num : wordBits x ≤ accBits k b
  den : wordBits y ≤ accBits k b

theorem start (b : ℕ) : Acc b 0 0 0 1 :=
  ⟨by decide, by simp, Nat.zero_le _, by simp [accBits]⟩

/-- In particular the intermediate products fit at the *next* prefix bound. -/
theorem products {x y d : ℤ} {q : ℚ} {s : ℚ} (h : Acc b k s x y) (f : Fits b q)
    (hd : wordBits d ≤ 1) :
    wordBits (q.num*d) ≤ b+1 ∧ wordBits (q.num*d*y) ≤ accBits k b+b+1 ∧
    wordBits (x*(q.den : ℤ)) ≤ accBits k b+b ∧ wordBits (y*(q.den : ℤ)) ≤ accBits k b+b := by
  have u := (bits_mul_bound q.num d).trans (Nat.add_le_add f.1 hd)
  exact ⟨u, (bits_mul_bound ..).trans (by have := h.den; omega),
    (bits_mul_bound ..).trans (Nat.add_le_add h.num f.2),
    (bits_mul_bound ..).trans (Nat.add_le_add h.den f.2)⟩

theorem accumulate {x y d : ℤ} {q s : ℚ} (h : Acc b k s x y) (f : Fits b q)
    (hd : wordBits d ≤ 1) :
    Acc b (k+1) (s + q * (d : ℚ)) (x*q.den - q.num*d*y) (y*q.den) := by
  obtain ⟨_, right, left, den⟩ := products h f hd
  have hy := h.pos
  have hq := q.den_pos
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have ey : (y : ℚ) ≠ 0 := by positivity
    have eq : (q.den : ℚ) ≠ 0 := by positivity
    have repr : (q.num : ℚ) = q * q.den := (div_eq_iff eq).mp (Rat.num_div_den q)
    have val := (div_eq_iff ey).mp h.value
    push_cast
    rw [val, repr]
    field_simp
    ring
  · rw [acc_succ]
    exact bits_sub_bound _ _ (Nat.le_succ_of_le left) right
  · rw [acc_succ]
    omega

theorem halve {x y : ℤ} {s : ℚ} (h : Acc b n s x y) :
    (x : ℚ) / ((y+y : ℤ) : ℚ) = -s / 2 ∧
    wordBits x ≤ halfBits n b ∧ wordBits (y+y) ≤ halfBits n b := by
  refine ⟨?_, Nat.le_succ_of_le h.num, bits_add_bound _ _ h.den h.den⟩
  rw [Int.cast_add, ← h.value, div_div, mul_two]

theorem combine (q r : ℚ) :
    ((q.num*(r.den : ℤ) + r.num*(q.den : ℤ) : ℤ) : ℚ) /
      ((r.den * (q.den : ℤ) : ℤ) : ℚ) = q + r := by
  have hr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  push_cast
  rw [(div_eq_iff hq).mp (Rat.num_div_den q), (div_eq_iff hr).mp (Rat.num_div_den r)]
  field_simp

#print axioms queries_row
#print axioms accumulate
#print axioms halve
#print axioms combine

end CVPRelease.WarmTargets
