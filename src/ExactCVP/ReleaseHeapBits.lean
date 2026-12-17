import ExactCVP.ReleaseHeapBasic

/-!
# Bit potential of physical destinations

All sums count occurrences. The estimates use the actual widths of the
base and each address, with no maximum word width or bound on guest addresses.
-/

namespace CVPRelease.Heap

open LinftySVP.Algorithm Guest

variable {F a j : ℕ} {g m : Memory} {xs : List ℕ}

@[simp] theorem logBits_nil (F : ℕ) : logBits F [] = 0 := rfl

theorem logBits_append (F : ℕ) (xs ys : List ℕ) :
    logBits F (xs ++ ys) = logBits F xs + logBits F ys := by
  simp [logBits]

theorem logBits_snoc (F : ℕ) (xs : List ℕ) (a : ℕ) :
    logBits F (xs ++ [a]) = logBits F xs + (addressBits (data F a) + 1) := by
  rw [logBits_append]
  simp [logBits]

/-- In particular, a recorded zero pointer still pays for one occurrence. -/
theorem logBits_eq (F : ℕ) (xs : List ℕ) :
    logBits F xs = (xs.map (fun i => addressBits (data F i))).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [logBits, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem length_le_logBits (F : ℕ) (xs : List ℕ) : xs.length ≤ logBits F xs := by
  rw [logBits_eq]
  omega

/-- The extra lane bit suffices for both sorts of physical address. -/
theorem slot_bits_le (F j : ℕ) :
    addressBits (slot F j) ≤ addressBits F + addressBits j + 1 := by
  apply Nat.size_le.mpr
  have hF : F + 1 ≤ 2 ^ addressBits F := Nat.lt_size_self F
  have hj : j + 1 ≤ 2 ^ addressBits j := Nat.lt_size_self j
  have h := Nat.mul_le_mul hF hj
  rw [pow_succ, pow_add]
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
  unfold slot
  omega

theorem data_bits_le (F a : ℕ) :
    addressBits (data F a) ≤ addressBits F + addressBits a + 1 :=
  (Nat.size_le_size (show data F a ≤ slot F a by unfold data slot; omega)).trans
    (slot_bits_le F a)

theorem logBits_snoc_le (F : ℕ) (xs : List ℕ) (a : ℕ) :
    logBits F (xs ++ [a]) ≤ logBits F xs + addressBits F + addressBits a + 2 := by
  rw [logBits_snoc]
  have := data_bits_le F a
  omega

/-- A per-write linear bound, summed over the actual logical destinations. -/
theorem logBits_le (F : ℕ) (xs : List ℕ) :
    logBits F xs ≤ (xs.map (fun i => addressBits F + addressBits i + 2)).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    simp only [logBits, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (Nat.add_le_add_right (data_bits_le F i) 1) ih

/-- Use the same conversion from a stored integer as indirect RAM access. -/
def destination (F j : ℕ) (m : Memory) : ℕ := (m (slot F j)).toNat

/-- The potential charged at one pop, evaluated before either zero write. -/
def popCharge (F j : ℕ) (m : Memory) : ℕ := addressBits (destination F j m) + 1

theorem destination_last (h : Image F g (xs ++ [a]) m) :
    destination F xs.length m = data F a := by
  rw [destination, journal_last h, Int.toNat_natCast]

theorem popCharge_last (h : Image F g (xs ++ [a]) m) :
    popCharge F xs.length m = addressBits (data F a) + 1 := by
  rw [popCharge, destination_last h]

theorem popCharge_bits (h : Image F g (xs ++ [a]) m) :
    popCharge F xs.length m = bits (m (slot F xs.length)) + 1 := by
  rw [popCharge_last h, journal_last h]
  rfl

theorem logBits_pop (h : Image F g (xs ++ [a]) m) :
    logBits F (xs ++ [a]) = popCharge F xs.length m + logBits F xs := by
  rw [popCharge_last h, logBits_snoc, Nat.add_comm]

end CVPRelease.Heap
