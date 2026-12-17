import ExactCVP.ReleaseAddressBasic

/-!
# Signed pointers and indirect reads

The addition that produces the physical address runs on both paths.
In particular, a negative pointer selects guest cell zero at F, even
when the host cell at address zero contains a different value.
-/

namespace CVPRelease.Address

open LinftySVP.Algorithm CVPRelease.Guest

variable {P : Program} {pc r F i : ℕ} {m g : Memory} {xs : List ℕ}

/-- The two possible landing registers are the destination and the scratch
address. In either case 226 retains its original signed value. -/
theorem indirectAt_returns (placed : Placed P pc (indirectAt pc r))
    (hr : r = 223 ∨ r = 225) (base : m 220 = F) :
    Returns P pc m (pc + 4) (m.update r (data F (m 226).toNat))
      (indirectFuel (m 226)) (indirectCost F pc (m 226)) {r} := by
  have range : 223 ≤ r ∧ r ≤ 227 := by omega
  have h₀ : P[pc]? = some (.add r 226 226) :=
    placed 0 (by rw [indirectAt_length]; decide)
  have h₁ : P[pc + 1]? = some (.jmpPos 226 (pc + 3)) :=
    placed 1 (by rw [indirectAt_length]; decide)
  have h₂ : P[pc + 2]? = some (.const r 0) :=
    placed 2 (by rw [indirectAt_length]; decide)
  have h₃ : P[pc + 3]? = some (.add r 220 r) :=
    placed 3 (by rw [indirectAt_length]; decide)
  have doubled := double_step h₀ range m
  have jumped := jump_step h₁ (m.update r (m 226 + m 226))
  have keep : (m.update r (m 226 + m 226)) 226 = m 226 := by
    rw [Finsupp.update_apply, ite_eq_right (show 226 ≠ r by omega)]
  rw [keep] at jumped
  have branch := doubled.seq jumped
  rw [Finset.union_empty] at branch
  have last := finish_offset h₃ range base (m 226).toNat
  unfold indirectCost indirectFuel
  by_cases hp : 0 < m 226
  · have offset : m 226 + m 226 = ↑(2 * (m 226).toNat : ℕ) := by omega
    rw [ite_eq_left hp, offset] at branch
    rw [ite_eq_left hp, ite_eq_left hp, Nat.add_zero]
    exact branch.seq_same last
  · rw [ite_eq_right hp] at branch
    have cleared := branch.seq_same (put_step h₂ range _)
    have offset : (0 : ℤ) = ↑(2 * (m 226).toNat : ℕ) := by omega
    rw [Finsupp.update_idem, show bits (0 : ℤ) = 0 from rfl, Nat.add_zero] at cleared
    rw [← offset] at last
    rw [ite_eq_right hp, ite_eq_right hp]
    exact cleared.seq_same last

/-- Translate the previously fetched pointer for an indirect store.
No value in the guest data or journal is read by this interval. -/
theorem indirectDest_returns (placed : Placed P pc (indirectDest pc)) (base : m 220 = F) :
    Returns P pc m (pc + 4) (m.update 223 (data F (m 226).toNat))
      (indirectFuel (m 226)) (indirectCost F pc (m 226)) {223} :=
  indirectAt_returns placed (Or.inl rfl) base

/-- The scratch address at exit is the address of the second read. -/
noncomputable def indirectLoadMem (m : Memory) (F : ℕ) (p v : ℤ) : Memory :=
  ((m.update 226 p).update 225 (data F p.toNat)).update 224 v

theorem readMem_operand (m : Memory) (F i : ℕ) (p : ℤ) :
    readMem m F 226 i p 226 = p := by
  simp [readMem, Finsupp.update_apply]

theorem replace_scratch (m : Memory) (F i : ℕ) (p w : ℤ) :
    (readMem m F 226 i p).update 225 w = (m.update 226 p).update 225 w := by
  ext a
  by_cases ha : a = 225 <;> simp [readMem, Finsupp.update_apply, ha]

/-- The two physical reads work even when the journal has no invariant.
Both values refer to the incoming memory, including for a self-pointer. -/
theorem indirectLoad_physical (placed : Placed P pc (indirectLoad pc i))
    (hf : 257 ≤ F) (base : m 220 = F) :
    let p := m (data F i)
    let v := m (data F p.toNat)
    Returns P pc m (pc + 8) (indirectLoadMem m F p v)
      (3 + indirectFuel p + 1) (indirectLoadCost F pc i p v) {225, 226, 224} := by
  unfold indirectLoad at placed
  have start := placed_left placed
  have first := readDirect_physical (placed_left start) (Or.inl rfl) hf base
  have addr := indirectAt_returns (pc := pc + 3) (placed_right start) (Or.inr rfl)
    ((first.unchanged 220 (by decide)).trans base)
  rw [readMem_operand, replace_scratch] at addr
  have both := first.seq addr
  let p := m (data F i)
  have second := fetch_physical (m := (m.update 226 p).update 225 (data F p.toNat))
    (F := F) (a := p.toNat) (placed_right placed) (by decide) (by simp [Finsupp.update_apply])
  rw [both.unchanged (data F p.toNat) (by unfold data; omega)] at second
  have path := both.seq second
  have writes : (({225, 226} : Finset ℕ) ∪ {225}) ∪ {224} = {225, 226, 224} := by decide
  rw [writes] at path
  exact path

/-- With a guest image, the physical program implements guest dereference. -/
theorem indirectLoad_returns (placed : Placed P pc (indirectLoad pc i))
    (hf : 257 ≤ F) (base : m 220 = F) (im : Image F g xs m) :
    Returns P pc m (pc + 8)
      (indirectLoadMem m F (g i) (g (g i).toNat))
      (3 + indirectFuel (g i) + 1)
      (indirectLoadCost F pc i (g i) (g (g i).toNat)) {225, 226, 224} := by
  have h := indirectLoad_physical placed hf base
  dsimp only at h
  rw [im.values i, im.values] at h
  exact h

end CVPRelease.Address
