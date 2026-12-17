import ExactCVP.ReleaseTagsLoop

/-!
# Charging the actual trace to sparse guest space

There is one load of the header and one load per declared position.
Duplicates in the data do not create duplicates in the address list.
Zero words are included in the scan and cost zero payload bits.
-/

namespace CVPRelease.Tags

open LinftySVP.Algorithm (Memory bits addressBits space bits_add_bound bits_sub_bound)

variable {F out pc n i : ℕ} {m g : Memory} {a z : ℤ}

theorem mem_cells : i ∈ cells out n ↔ out < i ∧ i ≤ out+n := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    rw [cells, List.mem_cons, ih]
    omega

theorem cells_nodup (out n : ℕ) : (out :: cells out n).Nodup := by
  rw [List.nodup_cons, mem_cells]
  refine ⟨by omega, ?_⟩
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [cells, List.nodup_cons, mem_cells]
    exact ⟨by omega, ih⟩

theorem cells_width (h : Buffer out n g m) :
    ((cells out n).map (fun i => bits (m i))).sum = Export.payloadBits n g := by
  induction n with
  | zero => simp [cells, Export.payloadBits]
  | succ n ih =>
    have short : Buffer out n g m :=
      ⟨h.low, h.dst, fun i hi => h.payload i (by omega)⟩
    rw [cells, List.map_cons, List.sum_cons, h.last, ih short, Export.payloadBits,
      Export.payloadBits, Finset.sum_range_succ, Nat.add_comm]

theorem IsBit.width (ha : IsBit a) : bits a ≤ 1 := by
  rcases ha with rfl | rfl <;> decide

theorem sign_width (z : ℤ) : bits (sign z) ≤ 1 := by
  rw [sign_eq]
  split_ifs <;> decide

theorem square_width (z : ℤ) : bits (sign z * sign z) ≤ 1 := by
  rw [sign_eq]
  split_ifs <;> decide

theorem checkCost_le (ha : IsBit a) (z : ℤ) : checkCost a z ≤ 150 + 5 * bits z := by
  have twice : bits (z+z) ≤ bits z + 1 := bits_add_bound z z le_rfl le_rfl
  have three : bits 3 = 2 := rfl
  have diff := bits_sub_bound (z+z) 3 (L := bits z + 2) (by omega) (by omega)
  have q := Nat.succ_le_succ (sign_width z)
  have sq := Nat.mul_le_mul q q
  have prod := Nat.mul_le_mul (Nat.succ_le_succ ha.width) (Nat.succ_le_succ (square_width z))
  simp only [Nat.succ_eq_add_one] at sq prod
  unfold checkCost
  omega

theorem finishCost_le (ha : IsBit a) (z : ℤ) : finishCost a z ≤ 90 := by
  have one := sign_width z
  have add : bits (sign z + 1) ≤ 2 := bits_add_bound _ _ (L := 1) one le_rfl
  have small : bits ((sign z + 1) / 2) ≤ 1 := by
    rw [sign_eq]
    split_ifs <;> decide
  have prod := Nat.mul_le_mul (Nat.succ_le_succ ha.width) (Nat.succ_le_succ small)
  simp only [Nat.succ_eq_add_one] at prod
  unfold finishCost
  omega

theorem exitCost_le (ha : IsBit a) (F pc : ℕ) (z : ℤ) :
    exitCost pc a z ≤ 125 * Export.scale F pc := by
  have x : addressBits (pc+10) ≤ addressBits pc + 4 + 1 := Clear.bits_add_le pc 10
  have y : addressBits (pc+19) ≤ addressBits pc + 5 + 1 := Clear.bits_add_le pc 19
  have := finishCost_le ha z
  unfold exitCost Export.scale
  omega

theorem setupCost_le (room : out+n ≤ F) (ha : IsBit a) (pc : ℕ) :
    setupCost out n a ≤ 150 * Export.scale F pc := by
  have dst : addressBits out ≤ addressBits F := Nat.size_le_size (by omega)
  have len : addressBits n ≤ addressBits F := Nat.size_le_size (by omega)
  have := ha.width
  unfold setupCost Export.scale
  omega

theorem roundCost_le (room : out+(n+1) ≤ F) (ha : IsBit a) (pc : ℕ) (z : ℤ) :
    roundCost out pc n a z ≤ 260 * Export.scale F pc + 6 * bits z := by
  have dst : addressBits out ≤ addressBits F := Nat.size_le_size (by omega)
  have len : addressBits (n+1) ≤ addressBits F := Nat.size_le_size (by omega)
  have ptr : addressBits (out+(n+1)) ≤ addressBits F := Nat.size_le_size room
  have x : addressBits (pc+10) ≤ addressBits pc + 4 + 1 := Clear.bits_add_le pc 10
  have y : addressBits (pc+8) ≤ addressBits pc + 4 + 1 := Clear.bits_add_le pc 8
  have := checkCost_le ha z
  unfold roundCost fetchCost Export.scale
  omega

theorem loopCost_le (room : out+n ≤ F) (ha : IsBit a) (pc : ℕ) (g : Memory) (z : ℤ) :
    loopCost out pc g n a z ≤ 125 * Export.scale F pc +
      260 * (n * Export.scale F pc) + 6 * Export.payloadBits n g := by
  induction n generalizing a z with
  | zero =>
    simpa only [loopCost, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Export.payloadBits,
      Finset.range_zero, Finset.sum_empty] using exitCost_le ha F pc z
  | succ n ih =>
    have tail := ih (by omega) (keep_spec ha (g (n+1))).1 (g (n+1))
    have head := roundCost_le room ha pc (g (n+1))
    rw [loopCost, Nat.succ_mul n (Export.scale F pc), Export.payloadBits, Finset.sum_range_succ]
    unfold Export.payloadBits at tail
    omega

/-- Regardless of the accumulator, every raw word contributes at least
the load width and both operands of the first addition to the clock. -/
theorem paid_widths (out pc n : ℕ) (g : Memory) (a z : ℤ) :
    3 * Export.payloadBits n g ≤ loopCost out pc g n a z := by
  induction n generalizing a z with
  | zero => simp [Export.payloadBits]
  | succ n ih =>
    have tail := ih (keep a (g (n+1))) (g (n+1))
    rw [loopCost, Export.payloadBits, Finset.sum_range_succ]
    unfold Export.payloadBits at tail
    unfold roundCost fetchCost checkCost
    omega

/-- The constant multiplying guest space is independent of the length,
capacity, counter, guest program, and placement. -/
def budget (F pc n : ℕ) (g : Memory) : ℕ :=
  275 * ((1+n) * (1 + addressBits F + addressBits pc)) + 6 * space g

theorem bill_bounds (room : out+n ≤ F) (ha : IsBit a) (pc : ℕ) (g : Memory) :
    3 * Export.payloadBits n g ≤ bill out pc n g a ∧
    bill out pc n g a ≤ 275 * ((1+n) * Export.scale F pc) + 6 * Export.payloadBits n g ∧
    bill out pc n g a ≤ budget F pc n g := by
  have lo := paid_widths out pc n g a 0
  have init := setupCost_le room ha pc
  have loop := loopCost_le room ha pc g 0
  have reads := Export.read_bits_le_space n g
  rw [bill, budget, ← Export.scale, Nat.add_mul, Nat.one_mul]
  omega

theorem steps_eq (n : ℕ) : steps n = 13 + 10*n := by unfold steps loopSteps; omega

theorem steps_le (F pc n : ℕ) (g : Memory) : steps n ≤ budget F pc n g := by
  have h : (1+n) * 1 ≤ (1+n) * (1 + addressBits F + addressBits pc) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [steps_eq, budget]
  omega

#print axioms bill_bounds

end CVPRelease.Tags
