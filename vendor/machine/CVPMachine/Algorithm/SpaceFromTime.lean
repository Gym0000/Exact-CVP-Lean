-- Adapted for the Lean 4.36 module system. See NOTICE.md.
module

public import CVPMachine.Algorithm.Specification

@[expose] public section

/-!
# Sparse RAM space follows charged time

Each machine write adds at most twice its instruction charge to live storage.
Consequently every execution has peak space bounded by initial space plus
twice charged time. No uniform bound on all memory values is needed.

This is a theorem about the log-cost sparse RAM of `Model`. It does not give a
dense-address word-RAM storage bound. Frame preservation, the representation of
live data, and all actual instruction charges remain proof obligations.
-/

noncomputable section

namespace CVPMachine.Algorithm

private theorem bits_add_bound (x y : ℤ) {L : ℕ}
    (hx : bits x ≤ L) (hy : bits y ≤ L) : bits (x + y) ≤ L + 1 := by
  have hx' : x.natAbs < 2 ^ L := Nat.size_le.mp hx
  have hy' : y.natAbs < 2 ^ L := Nat.size_le.mp hy
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

private theorem bits_sub_bound (x y : ℤ) {L : ℕ}
    (hx : bits x ≤ L) (hy : bits y ≤ L) : bits (x - y) ≤ L + 1 := by
  simpa [sub_eq_add_neg, bits, CVPMachine.RAM.bits] using
    bits_add_bound x (-y) hx (by simpa [bits, CVPMachine.RAM.bits] using hy)

private theorem bits_mul_bound (x y : ℤ) : bits (x * y) ≤ bits x + bits y := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, pow_add]
  have hy : y.natAbs < 2 ^ bits y := Nat.size_le.mp le_rfl
  exact (mul_le_mul_of_nonneg_left hy.le (Nat.zero_le _)).trans_lt
    (mul_lt_mul_of_pos_right (Nat.size_le.mp le_rfl) (by positivity))

private theorem bits_emod_bound (x y : ℤ) : bits (x % y) ≤ bits x + bits y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hnonneg := Int.emod_nonneg x hy
    have hlt := Int.emod_lt x hy
    have hnat : (x % y).natAbs < y.natAbs := by omega
    exact (Nat.size_le_size hnat.le).trans (by change bits y ≤ bits x + bits y; omega)

private theorem pointer_bits_bound (x : ℤ) : addressBits x.toNat ≤ bits x := by
  apply Nat.size_le_size
  omega

/-- Each deterministic instruction can grow sparse storage only in proportion
to the bit cost already charged for that same instruction. -/
theorem exec_space_growth (i : Instr) (m : Memory) (pc : ℕ) :
    space (i.exec pc m).2 ≤ space m + 2 * instructionCost m i := by
  cases i with
  | const d z =>
    have h := space_update_le m d z
    change space (m.update d z) ≤ _
    dsimp only [instructionCost, CVPMachine.RAM.Instr.cost, addressBits, bits] at *
    omega
  | add d a b =>
    have h := space_update_le m d (m a + m b)
    have hv := bits_add_bound (m a) (m b)
      (L := bits (m a) + bits (m b)) (by omega) (by omega)
    change space (m.update d (m a + m b)) ≤ _
    dsimp only [instructionCost, CVPMachine.RAM.Instr.cost, addressBits, bits] at *
    omega
  | sub d a b =>
    have h := space_update_le m d (m a - m b)
    have hv := bits_sub_bound (m a) (m b)
      (L := bits (m a) + bits (m b)) (by omega) (by omega)
    change space (m.update d (m a - m b)) ≤ _
    dsimp only [instructionCost, CVPMachine.RAM.Instr.cost, addressBits, bits] at *
    omega
  | mul d a b =>
    have h := space_update_le m d (m a * m b)
    have hv := bits_mul_bound (m a) (m b)
    change space (m.update d (m a * m b)) ≤ _
    dsimp only [instructionCost, CVPMachine.RAM.Instr.cost, addressBits, bits] at *
    nlinarith
  | ediv d a b =>
    have h := space_update_le m d (m a / m b)
    have hv : bits (m a / m b) ≤ bits (m a) :=
      Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    change space (m.update d (m a / m b)) ≤ _
    dsimp only [instructionCost, CVPMachine.RAM.Instr.cost, addressBits, bits] at *
    nlinarith
  | emod d a b =>
    have h := space_update_le m d (m a % m b)
    have hv := bits_emod_bound (m a) (m b)
    change space (m.update d (m a % m b)) ≤ _
    dsimp only [instructionCost, CVPMachine.RAM.Instr.cost, addressBits, bits] at *
    nlinarith
  | load d a =>
    have h := space_update_le m d (m (m a).toNat)
    change space (m.update d (m (m a).toNat)) ≤ _
    dsimp only [instructionCost, CVPMachine.RAM.Instr.cost, addressBits, bits] at *
    omega
  | store a b =>
    have h := space_update_le m (m a).toNat (m b)
    have ha := pointer_bits_bound (m a)
    change space (m.update (m a).toNat (m b)) ≤ _
    dsimp only [instructionCost, CVPMachine.RAM.Instr.cost, addressBits, bits] at *
    omega
  | jmpPos a target => simp only [CVPMachine.RAM.Instr.exec]; omega
  | randBit d => simp only [CVPMachine.RAM.Instr.exec]; omega
  | halt => simp only [CVPMachine.RAM.Instr.exec]; omega

/-- A single actual random or deterministic step preserves an affine peak/time
invariant. `offset` permits use from a state with nonzero accumulated time. -/
theorem step_peak_time_invariant (P : Program) (s t : State) (base offset : ℕ)
    (hwell : WellFormed s) (hpeak : s.peak + offset ≤ base + 2 * s.time)
    (ht : t ∈ (step P s).support) : t.peak + offset ≤ base + 2 * t.time := by
  have hmem : space s.mem ≤ s.peak := hwell
  unfold step CVPMachine.RAM.step at ht
  split at ht
  · have heq := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    exact hpeak
  · split at ht
    · have heq := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      exact hpeak
    · have heq := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      change max s.peak (space s.mem) + offset ≤ base + 2 * (s.time + 1)
      omega
    · rename_i d hlookup
      obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      have h := space_update_le s.mem d (if b then (1 : ℤ) else 0)
      have hb : bits (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> decide
      dsimp only [CVPMachine.RAM.State.advance, CVPMachine.RAM.Instr.cost,
        addressBits, bits, space] at *
      omega
    · rename_i i hhalt hrand hlookup
      have heq := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      have h := exec_space_growth i s.mem s.pc
      dsimp only [CVPMachine.RAM.State.advance]
      change max s.peak (space (i.exec s.pc s.mem).2) + offset ≤
        base + 2 * (s.time + instructionCost s.mem i)
      omega

/-- The affine peak/time invariant holds on every execution path. -/
theorem run_peak_time_invariant (P : Program) (fuel : ℕ) (s t : State)
    (base offset : ℕ) (hwell : WellFormed s)
    (hpeak : s.peak + offset ≤ base + 2 * s.time)
    (ht : t ∈ (run P fuel s).support) : t.peak + offset ≤ base + 2 * t.time := by
  induction fuel generalizing s t with
  | zero =>
    have heq := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    exact hpeak
  | succ fuel ih =>
    obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    exact ih u t (step_wellFormed P s u hwell hu)
      (step_peak_time_invariant P s u base offset hwell hpeak hu) ht

/-- Relative form suitable for a caller that already has live memory and
nonzero charged time. The initial recorded peak is retained. -/
theorem peak_le_initial_plus_twice_elapsed (P : Program) (fuel : ℕ) (s t : State)
    (hwell : WellFormed s) (ht : t ∈ (run P fuel s).support) :
    t.peak ≤ s.peak + 2 * (t.time - s.time) := by
  have h := run_peak_time_invariant P fuel s t s.peak (2 * s.time) hwell le_rfl ht
  omega

/-- Every run from freshly initialized memory satisfies the generic peak bound.
There are no halting, local-width, or probability-event hypotheses. -/
theorem peak_le_input_plus_twice_time (P : Program) (fuel : ℕ) (m : Memory) (t : State)
    (ht : t ∈ (run P fuel (init m)).support) :
    t.peak ≤ space m + 2 * t.time := by
  simpa only [init, CVPMachine.RAM.init, Nat.sub_zero] using
    peak_le_initial_plus_twice_elapsed P fuel (init m) t (init_wellFormed m) ht

/-- A final all-executions contract needs only halting, correctness, and actual
time. The generic theorem supplies its space component. -/
theorem everyExecution_of_halt_legal_time (P : Program) (x : List Bool)
    (fuel T : ℕ) (Ok : Memory → Prop)
    (h : ∀ t ∈ (execute P x fuel).support,
      t.halted = true ∧ t.time ≤ T ∧ Ok t.mem) :
    EveryExecution P x fuel T (space (loadBits x) + 2 * T) Ok := by
  intro t ht
  obtain ⟨hh, htime, hok⟩ := h t ht
  refine ⟨hh, htime, ?_, hok⟩
  exact (peak_le_input_plus_twice_time P fuel (loadBits x) t ht).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 htime) _)

/-- The tagged input buffer has no live addresses beyond its declared length. -/
theorem loadBits_support_subset (x : List Bool) :
    (loadBits x).support ⊆ Finset.range (x.length + 1) := by
  classical
  intro a ha
  apply Finset.mem_range.mpr
  by_contra h
  have hzero : loadBits x a = 0 := by
    unfold loadBits
    rw [Finsupp.add_apply, Finset.sum_apply']
    rw [Finsupp.single_eq_of_ne (by omega), zero_add]
    apply Finset.sum_eq_zero
    intro i _
    apply Finsupp.single_eq_of_ne
    have := i.isLt
    omega
  exact (Finsupp.mem_support_iff.mp ha) hzero

/-- A deliberately simple quadratic envelope for the complete tagged input,
including its length header and the address bit lengths. -/
theorem space_loadBits_le (x : List Bool) :
    space (loadBits x) ≤ 3 * (x.length + 1) ^ 2 := by
  classical
  have hcell : ∀ a ∈ Finset.range (x.length + 1),
      addressBits a + bits (loadBits x a) + 1 ≤ 3 * (x.length + 1) := by
    intro a ha
    have ha' : a ≤ x.length := by simpa using Finset.mem_range.mp ha
    have hab : addressBits a ≤ x.length :=
      (Nat.size_le.mpr (show a < 2 ^ a from Nat.lt_two_pow_self)).trans ha'
    have hv : bits (loadBits x a) ≤ x.length + 2 := by
      by_cases ha0 : a = 0
      · subst a
        rw [loadBits_header]
        change Nat.size x.length ≤ x.length + 2
        exact (Nat.size_le.mpr
          (show x.length < 2 ^ x.length from Nat.lt_two_pow_self)).trans (by omega)
      · have hi : a - 1 < x.length := by omega
        have h := loadBits_bit x ⟨a - 1, hi⟩
        have haddr : 1 + (a - 1) = a := by omega
        simp only [haddr] at h
        rw [h]
        split
        · exact (show bits (2 : ℤ) = 2 from rfl).le.trans (by omega)
        · exact (show bits (1 : ℤ) = 1 from rfl).le.trans (by omega)
    omega
  change (loadBits x).support.sum
    (fun a => addressBits a + bits (loadBits x a) + 1) ≤ _
  calc
    _ ≤ ∑ a ∈ Finset.range (x.length + 1),
        (addressBits a + bits (loadBits x a) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (loadBits_support_subset x)
        (by intros; omega)
    _ ≤ ∑ _a ∈ Finset.range (x.length + 1), 3 * (x.length + 1) :=
      Finset.sum_le_sum hcell
    _ = 3 * (x.length + 1) ^ 2 := by simp; ring

end CVPMachine.Algorithm
