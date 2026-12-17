import ExactCVP.ReleaseExitFields
import ExactCVP.ReleaseMatVec

/-!
# A fixed power for the public scratch address

The original length in register 242 need not bound any of the high pointers.
We bound the public response separately, and then add the exclusive end of
the transported vector. Only the bit length of this sum enters the price.
-/

namespace CVPRelease.Transport

open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate length_rate scale_rate)
open WalkFinish (sum_size product_size)

/-- Value after exactly `j` squarings of the biased length. -/
def power (L j : ℕ) : ℕ := Nat.pow (L + 256) (Nat.pow 2 j)

theorem power_zero (L : ℕ) : power L 0 = L + 256 := by simp [power, Nat.pow_eq]

theorem power_succ (L j : ℕ) : power L (j+1) = power L j * power L j := by
  simp only [power, Nat.pow_eq]
  rw [pow_succ 2 j, pow_mul, sq]

/-- A degree estimate with all coefficients absorbed in the fixed bias. -/
private def Under (L x d : ℕ) : Prop := x ≤ (L + 256) ^ d

namespace Under

variable {L x y i j : ℕ}

private theorem weaken (h : Under L x i) (ij : i ≤ j) : Under L x j :=
  Nat.le_trans h (Nat.pow_le_pow_right (by omega) ij)

private theorem small (h : x ≤ L + 256) : Under L x 1 := by
  simpa only [Under, pow_one] using h

private theorem add (a : Under L x i) (b : Under L y j) :
    Under L (x+y) (max i j + 1) := by
  unfold Under
  rw [pow_succ]
  exact (Nat.add_le_add (a.weaken (le_max_left i j)) (b.weaken (le_max_right i j))).trans
    ((two_mul _).symm.le.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)))

private theorem mul (a : Under L x i) (b : Under L y j) : Under L (x*y) (i+j) := by
  unfold Under
  rw [pow_add]
  exact Nat.mul_le_mul a b

private theorem pow (a : Under L x i) (k : ℕ) : Under L (Nat.pow x k) (i*k) := by
  unfold Under
  rw [Nat.pow_eq, pow_mul]
  exact Nat.pow_le_pow_left a _

end Under

private theorem bias (L : ℕ) : Under L (Nat.pow 2 40) 5 := by
  have h : Under L 256 1 := Under.small (by omega)
  rw [show Nat.pow 2 40 = Nat.pow 256 5 by decide]
  exact h.pow 5

private theorem base_degree (L : ℕ) : Under L (InputBounds.base L) 2 := by
  have four : Under L 4 1 := Under.small (by omega)
  have next : Under L (L+1) 1 := Under.small (by omega)
  exact four.mul next

private theorem large_degree (L : ℕ) : Under L (Nat.pow (InputBounds.base L) 41) 82 :=
  (base_degree L).pow 41

/-- The bias covers the factor 2^40 in five powers. Each of the 41
copies of 4*(L+1) costs two more powers. -/
private theorem width_degree (L : ℕ) : Under L (InputBounds.W L) (5+82) := by
  unfold InputBounds.W
  exact Under.mul (bias L) (large_degree L)

theorem power_eq (L j : ℕ) : power L j = (L + 256) ^ (2 ^ j) := by
  simp only [power, Nat.pow_eq]

/-- This bound includes the extra cell at address zero and holds at length zero. -/
theorem reply_bound (L : ℕ) : ResultBits.reply L + 1 ≤ power L 10 := by
  have len : Under L L 1 := Under.small (by omega)
  have one : Under L 1 1 := Under.small (by omega)
  have two : Under L 2 1 := Under.small (by omega)
  have three : Under L 3 1 := Under.small (by omega)
  have c : Under L 72 1 := Under.small (by omega)
  have d : Under L 128 1 := Under.small (by omega)
  have w := width_degree L
  have r := (c.mul ((((len.add len).add w).add one).pow 11)).add w
  have p := (((three.add len).add w).add
    (two.mul (one.add (len.mul (one.add (one.add (len.mul w))))))).add one
  have base := (r.add (two.mul p)).add three
  have wire := (d.mul ((len.add one).pow 3)).mul ((w.add one).pow 3)
  have digits := (len.add (w.add base)).add wire
  have reply := ((len.mul ((two.mul digits).add two)).add one).add one
  rw [power_eq]
  exact reply.weaken (j := 2^10) (by decide)

/-- Address installed in 204. The gap is never traversed. -/
def pointer (L dst n : ℕ) : ℕ := dst + n + power L 10

theorem pointer_room (L dst n : ℕ) :
    dst + n ≤ pointer L dst n ∧ ResultBits.reply L + 1 ≤ pointer L dst n :=
  ⟨Nat.le_add_right .., (reply_bound L).trans (Nat.le_add_left ..)⟩

/-- Width budget for the power, including the initial addition. -/
def powerBits (L : ℕ) := 1024 * (VerifyBlock.bitCount L + 10)

theorem powerBits_eq (L : ℕ) : powerBits L = 1024 * (L.size + 10) := by
  rw [powerBits, VerifyBlock.bitCount_eq]
  rfl

theorem powerBits_le (L : ℕ) : powerBits L ≤ 1024 * (L + 10) := by
  rw [powerBits_eq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) 10)

theorem power_size (L j : ℕ) : (power L j).size ≤ 2^j * (L.size + 10) := by
  induction j with
  | zero =>
    rw [power_zero, pow_zero, one_mul]
    have sum := sum_size L 256
    have : (256 : ℕ).size = 9 := rfl
    omega
  | succ j ih =>
    rw [power_succ, pow_succ, Nat.mul_right_comm]
    exact (product_size _ _).trans ((Nat.add_le_add ih ih).trans_eq (mul_two _).symm)

theorem power_bits (L : ℕ) {j : ℕ} (h : j ≤ 10) :
    (power L j).size ≤ powerBits L := by
  rw [powerBits_eq]
  exact (power_size L j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) h))

/-- The public descriptor bound depends only on length and destination bit length. -/
def fieldBound (L dstBits : ℕ) := dstBits + powerBits L + 2

theorem pointer_size {n L : ℕ} (hn : n ≤ L) (dst : ℕ) :
    (pointer L dst n).size ≤ fieldBound L dst.size := by
  have rank := Nat.size_le_size hn
  have sum := sum_size dst n
  have ptr := sum_size (dst+n) (power L 10)
  have width := power_bits L (j := 10) le_rfl
  unfold fieldBound pointer
  rw [powerBits_eq] at width ⊢
  omega

theorem fieldBound_rate {d : Cost} (hd : HasRate d 0) :
    HasRate (fun n L => fieldBound L (d n L)) 0 :=
  (hd.add ((scale_rate 1024 (length_rate.add (const_rate 10))).mono
    (f := fun _ L => powerBits L) (fun _ L => powerBits_le L))).add (const_rate 2)

#print axioms power
#print axioms pointer
#print axioms powerBits
#print axioms fieldBound
#print axioms reply_bound
#print axioms pointer_size
#print axioms fieldBound_rate

end CVPRelease.Transport
