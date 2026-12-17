import ExactCVP.ReleaseGuest

/-!
# Charges for the physical log write

The two indirect stores pay for the pointer and the stored word. The scratch
address is built by additions, so its construction only incurs linear costs.
-/

namespace CVPRelease.Log

open LinftySVP.Algorithm CVPRelease.Guest

/-- The six charges in execution order, with the fixed register widths evaluated. -/
def charges (F n a : ℕ) (v : ℤ) : List ℕ :=
  [17 + addressBits (data F a) + bits v,
   25 + addressBits n + addressBits n,
   25 + addressBits (2 * n) + addressBits F,
   25 + addressBits (data F n) + 1,
   17 + addressBits (slot F n) + addressBits (data F a),
   25 + addressBits n + 1]

@[simp] theorem charges_length (F n a : ℕ) (v : ℤ) :
    (charges F n a v).length = 6 := rfl

/-- The exact time increment, independent of the entry PC and old cell contents. -/
def charge (F n a : ℕ) (v : ℤ) : ℕ := (charges F n a v).sum

theorem charge_eq (F n a : ℕ) (v : ℤ) :
    charge F n a v =
      136 + addressBits F + 3 * addressBits n + 2 * addressBits (data F a) +
      addressBits (2 * n) + addressBits (data F n) + addressBits (slot F n) + bits v := by
  simp only [charge, charges, List.sum_cons, List.sum_nil]
  omega

/-- The same bound covers even and odd physical addresses, including index zero. -/
theorem slot_bits_le (F j : ℕ) :
    addressBits (slot F j) ≤ addressBits F + addressBits j + 1 := by
  have hF : F + 1 ≤ 2 ^ addressBits F := Nat.lt_size_self F
  have hj : j + 1 ≤ 2 ^ addressBits j := Nat.lt_size_self j
  apply Nat.size_le.mpr
  rw [pow_succ, pow_add]
  unfold slot
  nlinarith [Nat.mul_le_mul hF hj]

theorem data_bits_le (F a : ℕ) :
    addressBits (data F a) ≤ addressBits F + addressBits a + 1 :=
  (Nat.size_le_size (Nat.le_succ (data F a))).trans (slot_bits_le F a)

theorem double_bits_le (n : ℕ) : addressBits (2 * n) ≤ addressBits n + 1 := by
  have hn : n < 2 ^ addressBits n := Nat.lt_size_self n
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

/-- A bound in the widths of the four inputs alone. -/
def budget (F n a : ℕ) (v : ℤ) : ℕ :=
  141 + 5 * addressBits F + 6 * addressBits n + 2 * addressBits a + bits v

theorem charge_le (F n a : ℕ) (v : ℤ) : charge F n a v ≤ budget F n a v := by
  rw [charge_eq, budget]
  have hd := data_bits_le F a
  have hn := data_bits_le F n
  have hs := slot_bits_le F n
  have h2 := double_bits_le n
  omega

end CVPRelease.Log
