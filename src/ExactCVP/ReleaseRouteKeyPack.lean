import ExactCVP.ReleaseRouteKeyWidth

/-!
# Bounded positional packing

The low field comes first. A radix is a multiplier, never a collection of
buckets. Fixed-length injection recovers even trailing zero fields.
-/

namespace CVPRelease.RouteKey

open LinftySVP.Algorithm (addressBits)

variable {j J N B l : ℕ}

/-- Executable bit length. Use the primitive logarithm for the program and
relate it to the machine width in the proof. -/
def bitLength (a : ℕ) : ℕ := if a = 0 then 0 else a.log2 + 1

theorem bitLength_eq (a : ℕ) : bitLength a = addressBits a := by
  change bitLength a = a.size
  by_cases h : a = 0
  · subst a
    rfl
  rw [bitLength, ite_eq_right h]
  obtain ⟨hl, hu⟩ := (Nat.log2_eq_iff h).mp rfl
  exact Nat.le_antisymm (Nat.lt_size.mpr hl) (Nat.size_le.mpr hu)

/-- The fields can hold a group together with its side, or one entire
coordinate residue. For one group the route still needs a side bit. -/
def fieldBits (J N : ℕ) : ℕ := max (bitLength (N-1) + 1) (residueBits J)

/-- A scalar multiplier shared by all the fields of one key. -/
def radix (J N : ℕ) : ℕ := Nat.pow 2 (fieldBits J N)

theorem radix_eq (J N : ℕ) : radix J N = 2 ^ fieldBits J N := rfl

theorem fieldBits_pos (J N : ℕ) : 0 < fieldBits J N :=
  lt_of_lt_of_le (Nat.succ_pos _) (le_max_left ..)

theorem fieldBits_le (J N : ℕ) :
    fieldBits J N ≤ addressBits N + J + 1 := by
  rw [fieldBits, bitLength_eq]
  have h : addressBits (N-1) ≤ addressBits N := Nat.size_le_size (Nat.sub_le ..)
  unfold residueBits
  omega

theorem radix_width (J N : ℕ) : addressBits (radix J N) = fieldBits J N + 1 :=
  Nat.size_pow

theorem groups_fit (J N : ℕ) : 2*N ≤ radix J N := by
  have h : N-1 < 2 ^ bitLength (N-1) := by
    rw [bitLength_eq]
    exact Nat.lt_size_self _
  calc
    2*N ≤ 2 * 2 ^ bitLength (N-1) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (bitLength (N-1)+1) := (pow_succ' ..).symm
    _ ≤ radix J N := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left ..)

theorem residues_fit (hj : j ≤ J) (N : ℕ) : 2 ^ residueBits j ≤ radix J N :=
  Nat.pow_le_pow_right (by decide : 0 < 2) ((residueBits_mono hj).trans (le_max_right ..))

theorem four_pow_eq (J : ℕ) : 4 ^ J = (2 : ℕ) ^ (2*J) := by
  rw [pow_mul]
  rfl

theorem bitLength_all_ones (k : ℕ) : bitLength (2^k - 1) = k := by
  rw [bitLength_eq]
  change (2^k - 1 : ℕ).size = k
  apply Nat.le_antisymm
  · exact Nat.size_le.mpr (Nat.sub_lt (by positivity) (by decide))
  · cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      apply Nat.lt_size.mpr
      rw [pow_succ]
      have h : 0 < (2:ℕ)^k := by positivity
      omega

/-- With the prescribed inventory, all layers up to J use the same field width. -/
theorem fieldBits_four (hj : j ≤ J) : fieldBits j (4^J) = 2*J + 1 := by
  rw [fieldBits, four_pow_eq, bitLength_all_ones, residueBits]
  omega

theorem addressBits_four (J : ℕ) : addressBits (4^J) = 2*J + 1 := by
  rw [four_pow_eq]
  exact Nat.size_pow

theorem radix_four (hj : j ≤ J) : radix j (4^J) = 2 * 4^J := by
  rw [radix_eq, fieldBits_four hj, pow_succ', four_pow_eq]

/-- Positional packing, using a single product and sum per field. -/
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + B * pack B as

/-- The low field is recovered exactly by remainder, including at zero. -/
theorem pack_mod {a : ℕ} (ha : a < B) (as : List ℕ) :
    pack B (a :: as) % B = a := by
  rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem pack_eq_iff {xs ys : List ℕ} (hx : ∀ a ∈ xs, a < B)
    (hy : ∀ a ∈ ys, a < B) (len : xs.length = ys.length) :
    pack B xs = pack B ys ↔ xs = ys := by
  refine ⟨?_, congrArg (pack B)⟩
  intro he
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      obtain ⟨ha, hxs⟩ := List.forall_mem_cons.mp hx
      obtain ⟨hb, hys⟩ := List.forall_mem_cons.mp hy
      have e : a = b := by rw [← pack_mod ha xs, he, pack_mod hb]
      subst b
      rw [pack, pack, Nat.add_left_cancel_iff] at he
      exact congrArg (List.cons a) (ih hxs hys (Nat.succ.inj len)
        (Nat.mul_left_cancel (Nat.zero_lt_of_lt ha) he))

theorem pack_lt {xs : List ℕ} (hx : ∀ a ∈ xs, a < B) : pack B xs < B ^ xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.forall_mem_cons.mp hx
    rw [pack, List.length_cons, pow_succ']
    calc
      a + B * pack B xs < B + B * pack B xs := Nat.add_lt_add_right ha _
      _ = B * (pack B xs + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ B * B ^ xs.length := Nat.mul_le_mul_left B (ih hs)

theorem pack_width {xs : List ℕ} (hx : ∀ a ∈ xs, a < 2 ^ l) :
    addressBits (pack (2^l) xs) ≤ xs.length * l := by
  apply Nat.size_le.mpr
  rw [Nat.mul_comm, pow_mul]
  exact pack_lt hx

/-- Every recursive call of the packer processes a suffix. This stronger
statement covers any sublist, including a zero high field and an empty tail. -/
theorem pack_step_width {xs ys : List ℕ} {a : ℕ} (hx : ∀ v ∈ xs, v < 2 ^ l)
    (sub : (a :: ys).Sublist xs) :
    addressBits a ≤ l ∧ addressBits (pack (2^l) ys) ≤ ys.length * l ∧
    addressBits (2^l * pack (2^l) ys) ≤ xs.length * l ∧
    addressBits (a + 2^l * pack (2^l) ys) ≤ xs.length * l := by
  have hs : ∀ v ∈ a :: ys, v < 2 ^ l := fun v hv => hx v (sub.subset hv)
  obtain ⟨ha, ht⟩ := List.forall_mem_cons.mp hs
  have hu := (pack_width hs).trans (Nat.mul_le_mul_right l sub.length_le)
  exact ⟨Nat.size_le.mpr ha, pack_width ht,
    (Nat.size_le_size (Nat.le_add_left ..)).trans hu, hu⟩

end CVPRelease.RouteKey
