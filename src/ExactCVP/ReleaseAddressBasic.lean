import ExactCVP.ReleaseAddressCode

/-!
# Executing the relocation instructions

The single-instruction rules below expose exactly the terms charged by
the RAM. The eight-bit register addresses are the only fixed overhead.
-/

namespace CVPRelease.Address

open LinftySVP.Algorithm CVPRelease.Guest
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {P : Program} {pc r F i target : ℕ} {m g : Memory} {xs : List ℕ} {z : ℤ}

theorem reg_bits (hr : 223 ≤ r ∧ r ≤ 227) : addressBits r = 8 := by
  exact Nat.le_antisymm (Nat.size_le_size hr.2) (Nat.size_le_size hr.1)

theorem put_step (fetch : P[pc]? = some (.const r z)) (hr : 223 ≤ r ∧ r ≤ 227) (m : Memory) :
    Returns P pc m (pc + 1) (m.update r z) 1 (9 + bits z) {r} := by
  have h := Returns.one (m := m) (E := {r}) fetch (by simp) (by simp)
    (by simpa using hr) (by simp [writeTarget])
  change Returns P pc m (pc + 1) (m.update r z) 1 (1 + addressBits r + bits z) {r} at h
  rw [reg_bits hr] at h
  exact h

theorem base_step (fetch : P[pc]? = some (.add r 220 r)) (hr : 223 ≤ r ∧ r ≤ 227)
    (m : Memory) :
    Returns P pc m (pc + 1) (m.update r (m 220 + m r)) 1
      (25 + bits (m 220) + bits (m r)) {r} := by
  have h := Returns.one (m := m) (E := {r}) fetch (by simp) (by simp)
    (by simpa using hr) (by simp [writeTarget])
  change Returns P pc m (pc + 1) (m.update r (m 220 + m r)) 1
    (1 + addressBits r + 8 + addressBits r + bits (m 220) + bits (m r)) {r} at h
  rw [reg_bits hr] at h
  exact h

theorem double_step (fetch : P[pc]? = some (.add r 226 226)) (hr : 223 ≤ r ∧ r ≤ 227)
    (m : Memory) :
    Returns P pc m (pc + 1) (m.update r (m 226 + m 226)) 1
      (25 + bits (m 226) + bits (m 226)) {r} := by
  have h := Returns.one (m := m) (E := {r}) fetch (by simp) (by simp)
    (by simpa using hr) (by simp [writeTarget])
  change Returns P pc m (pc + 1) (m.update r (m 226 + m 226)) 1
    (1 + addressBits r + 8 + 8 + bits (m 226) + bits (m 226)) {r} at h
  rw [reg_bits hr] at h
  exact h

theorem jump_step (fetch : P[pc]? = some (.jmpPos 226 target)) (m : Memory) :
    Returns P pc m (if 0 < m 226 then target else pc + 1) m 1
      (9 + addressBits target + bits (m 226)) ∅ :=
  Returns.one (m := m) fetch (by simp) (by simp) (by simp) (by simp [writeTarget])

theorem fetch_step (fetch : P[pc]? = some (.load r 225)) (hr : 223 ≤ r ∧ r ≤ 227)
    (m : Memory) :
    Returns P pc m (pc + 1) (m.update r (m (m 225).toNat)) 1
      (17 + bits (m 225) + bits (m (m 225).toNat)) {r} := by
  have h := Returns.one (m := m) (E := {r}) fetch (by simp) (by simp)
    (by simpa using hr) (by simp [writeTarget])
  change Returns P pc m (pc + 1) (m.update r (m (m 225).toNat)) 1
    (1 + addressBits r + 8 + bits (m 225) + bits (m (m 225).toNat)) {r} at h
  rw [reg_bits hr] at h
  exact h

/-- Final addition shared by the direct and signed address calculations. -/
theorem finish_offset (fetch : P[pc]? = some (.add r 220 r)) (hr : 223 ≤ r ∧ r ≤ 227)
    (base : m 220 = F) (a : ℕ) :
    Returns P pc (m.update r (↑(2 * a : ℕ))) (pc + 1) (m.update r (data F a)) 1
      (25 + addressBits F + addressBits (2 * a)) {r} := by
  have h := base_step fetch hr (m.update r (↑(2 * a : ℕ)))
  have ne : 220 ≠ r := by omega
  simp only [Finsupp.update_apply, ite_eq_right ne, ite_true, base, Finsupp.update_idem,
    cast_bits] at h
  unfold data
  rw [Nat.cast_add]
  exact h

theorem directAt_returns (placed : Placed P pc (directAt r i))
    (hr : 223 ≤ r ∧ r ≤ 227) (base : m 220 = F) :
    Returns P pc m (pc + 2) (m.update r (data F i)) 2 (directCost F i) {r} := by
  have first : P[pc]? = some (.const r (↑(2 * i : ℕ))) := placed 0 (by rw [directAt_length]; decide)
  have last : P[pc + 1]? = some (.add r 220 r) := placed 1 (by rw [directAt_length]; decide)
  exact (put_step first hr m).seq_same (finish_offset last hr base i)

theorem directDest_returns (placed : Placed P pc (directDest i)) (base : m 220 = F) :
    Returns P pc m (pc + 2) (m.update 223 (data F i)) 2 (directCost F i) {223} :=
  directAt_returns placed (by decide) base

/-- A load through 225 is an actual indirect memory access at data F a. -/
theorem fetch_physical {a : ℕ} (placed : Placed P pc [.load r 225])
    (hr : 223 ≤ r ∧ r ≤ 227) (ptr : m 225 = (data F a : ℤ)) :
    Returns P pc m (pc + 1) (m.update r (m (data F a))) 1
      (fetchCost F a (m (data F a))) {r} := by
  have fetch : P[pc]? = some (.load r 225) := placed 0 (by simp)
  have h := fetch_step fetch hr m
  rw [ptr, Int.toNat_natCast, cast_bits] at h
  exact h

/-- Exact memory after a direct read. Both the scratch address and the
operand are observable. -/
noncomputable def readMem (m : Memory) (F r i : ℕ) (v : ℤ) : Memory :=
  (m.update 225 (data F i)).update r v

/-- Direct read on arbitrary memory, including an uninitialized journal. -/
theorem readDirect_physical (placed : Placed P pc (readDirect r i))
    (hr : r = 226 ∨ r = 227 ∨ r = 224)
    (hf : 257 ≤ F) (base : m 220 = F) :
    Returns P pc m (pc + 3) (readMem m F r i (m (data F i))) 3
      (readCost F i (m (data F i))) {225, r} := by
  unfold readDirect at placed
  have first := directAt_returns (placed_left placed) (by decide) base
  have last := fetch_physical (m := m.update 225 (data F i)) (F := F) (a := i)
    (placed_right placed) (by omega) (by simp [Finsupp.update_apply])
  rw [first.unchanged (data F i) (by unfold data; omega)] at last
  have h := first.seq last
  rw [Finset.singleton_union] at h
  exact h

/-- Includes either operand register and the value register for guest store. -/
theorem readDirect_returns (placed : Placed P pc (readDirect r i))
    (hr : r = 226 ∨ r = 227 ∨ r = 224)
    (hf : 257 ≤ F) (base : m 220 = F) (im : Image F g xs m) :
    Returns P pc m (pc + 3) (readMem m F r i (g i)) 3 (readCost F i (g i)) {225, r} := by
  have h := readDirect_physical placed hr hf base
  rw [im.values] at h
  exact h

end CVPRelease.Address
