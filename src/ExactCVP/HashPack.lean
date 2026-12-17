import ExactCVP.Base
import ExactCVP.HashCore
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace HashRAM

/-- Big-endian packing of the first i bits, matching the two accumulators. -/
def digits {k : ℕ} (f : Fin k → Bool) (i : ℕ) :=
  pack ((List.ofFn f).take i)

theorem digits_zero {k : ℕ} (f : Fin k → Bool) : digits f 0 = 0 := rfl

theorem digits_step {k : ℕ} (f : Fin k → Bool) (i : Fin k) :
    digits f (i.val+1) = 2 * digits f i.val + (f i).toNat := by
  have hi : i.val < (List.ofFn f).length := by simp
  unfold digits pack
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.foldl_append]
  simp

theorem digits_full {k : ℕ} (f : Fin k → Bool) : digits f k = pack (List.ofFn f) := by
  unfold digits
  rw [List.take_of_length_le (by simp)]

theorem digits_lt {k : ℕ} (f : Fin k → Bool) {i : ℕ} (hi : i ≤ k) :
    digits f i < 2 ^ i := by
  induction i with
  | zero => simp [digits_zero]
  | succ i ih =>
    have prev := ih (by omega)
    rw [digits_step f ⟨i, hi⟩, pow_succ, Fin.val_mk]
    have b := bool_bounds (f ⟨i, hi⟩)
    omega

theorem digits_bound {k : ℕ} (f : Fin k → Bool) (i : Fin k) :
    2 * digits f i.val < 2 ^ k := by
  have next := digits_lt f (i := i.val + 1) i.isLt
  have hle : 2 ^ (i.val + 1) ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) i.isLt
  rw [digits_step] at next
  omega

theorem bit_eq (b : Bool) (v : ℕ) : 2 * v + b.toNat = Nat.bit b v := by
  cases b <;> simp [Nat.bit, two_mul]

theorem digits_xor {k : ℕ} (f e : Fin k → Bool) {i : ℕ} (hi : i ≤ k) :
    digits (fun j => bne (f j) (e j)) i = Nat.xor (digits f i) (digits e i) := by
  induction i with
  | zero =>
    simp only [digits_zero]
    exact (Nat.xor_zero 0).symm
  | succ i ih =>
    have prev := ih (by omega)
    let j : Fin k := ⟨i, hi⟩
    rw [digits_step _ j, digits_step f j, digits_step e j, bit_eq, bit_eq, bit_eq]
    exact (congrArg (Nat.bit _) prev).trans (Nat.xor_bit _ _ _ _).symm

theorem xor_digit (b e : Bool) :
    ((e.toNat : ℤ) + b.toNat) % 2 = ((bne b e).toNat : ℤ) := by
  cases b <;> cases e <;> decide

def hashBits {k n : ℕ} (a : Fin k → Fin n → Bool) (x : Fin n → Bool) : Fin k → Bool :=
  fun j => dot (a j) x

def maskedBits {k n : ℕ} (e : Fin k → Bool) (a : Fin k → Fin n → Bool)
    (x : Fin n → Bool) : Fin k → Bool :=
  fun j => bne (dot (a j) x) (e j)

theorem digits_hash {k n : ℕ} (a : Fin k → Fin n → Bool) (x : Fin n → Bool) :
    digits (hashBits a x) k = hash a x := digits_full _

theorem digits_masked {k n : ℕ} (e : Fin k → Bool) (a : Fin k → Fin n → Bool)
    (x : Fin n → Bool) :
    digits (maskedBits e a x) k = Nat.xor (hash a x) (mask e) := by
  change digits (fun i => bne (hashBits a x i) (e i)) k = _
  rw [digits_xor _ _ le_rfl, digits_hash, digits_full]
  rfl

end HashRAM

theorem hash_keys_lt {k n : ℕ} (e : Fin k → Bool) (a : Fin k → Fin n → Bool)
    (x : Fin n → Bool) : hash a x < 2 ^ k ∧ Nat.xor (hash a x) (mask e) < 2 ^ k := by
  rw [← HashRAM.digits_masked, ← HashRAM.digits_hash]
  exact ⟨HashRAM.digits_lt _ le_rfl, HashRAM.digits_lt _ le_rfl⟩

end Pilot.B
