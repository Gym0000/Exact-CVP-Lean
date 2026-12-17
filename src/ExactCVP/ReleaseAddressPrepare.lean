import ExactCVP.ReleaseAddressIndirect

/-!
# Preparing complete guest loads and stores

Both paths finish just before the first instruction of the journal writer.
The read phase leaves the entire old image intact, including in the cases
where the guest destination is the original pointer or source cell.
-/

namespace CVPRelease.Address

open LinftySVP.Algorithm CVPRelease.Guest
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {P : Program} {pc d F i b : ℕ} {m g : Memory} {xs : List ℕ}

/-- Register 225 retains the address used for the indirect value read. -/
noncomputable def prepareLoadMem (m : Memory) (F d : ℕ) (p v : ℤ) : Memory :=
  (indirectLoadMem m F p v).update 223 (data F d)

/-- Register 225 retains the address used for the direct source read. -/
noncomputable def prepareStoreMem (m : Memory) (F b : ℕ) (p v : ℤ) : Memory :=
  (((m.update 226 p).update 223 (data F p.toNat)).update 225 (data F b)).update 224 v

def prepareFuel (p : ℤ) : ℕ := 6 + indirectFuel p

theorem prepareFuel_eq (p : ℤ) : prepareFuel p = if 0 < p then 9 else 10 := by
  unfold prepareFuel indirectFuel
  split <;> rfl

theorem prepareLoad_returns (placed : Placed P pc (prepareLoad pc d i))
    (hf : 257 ≤ F) (base : m 220 = F) (im : Image F g xs m) :
    Returns P pc m (pc + 10) (prepareLoadMem m F d (g i) (g (g i).toNat))
      (prepareFuel (g i)) (prepareLoadCost F pc d i (g i) (g (g i).toNat))
      {223, 224, 225, 226} := by
  unfold prepareLoad at placed
  have first := indirectLoad_returns (placed_left placed) hf base im
  have last := directDest_returns (placed_right placed)
    ((first.unchanged 220 (by decide)).trans base)
  have path := first.seq last
  have writes : ({225, 226, 224} : Finset ℕ) ∪ {223} = {223, 224, 225, 226} := by decide
  have steps : 3 + indirectFuel (g i) + 1 + 2 = prepareFuel (g i) := by
    unfold prepareFuel
    omega
  rw [writes, steps] at path
  exact path

theorem prepareStore_returns (placed : Placed P pc (prepareStore pc i b))
    (hf : 257 ≤ F) (base : m 220 = F) (im : Image F g xs m) :
    Returns P pc m (pc + 10) (prepareStoreMem m F b (g i) (g b))
      (prepareFuel (g i)) (prepareStoreCost F pc i b (g i) (g b))
      {223, 224, 225, 226} := by
  unfold prepareStore at placed
  have start := placed_left placed
  have first := readDirect_returns (placed_left start) (Or.inl rfl) hf base im
  have dest := indirectDest_returns (pc := pc + 3) (placed_right start)
    ((first.unchanged 220 (by decide)).trans base)
  rw [readMem_operand] at dest
  have both := first.seq dest
  have source := readDirect_returns (placed_right placed) (Or.inr (Or.inr rfl)) hf
    ((both.unchanged 220 (by decide)).trans base) (both.image hf im)
  have path := both.seq source
  have writes : (({225, 226} : Finset ℕ) ∪ {223}) ∪ {225, 224} = {223, 224, 225, 226} :=
    by decide
  have steps : 3 + indirectFuel (g i) + 3 = prepareFuel (g i) := by
    unfold prepareFuel
    omega
  have memory : readMem ((readMem m F 226 i (g i)).update 223 (data F (g i).toNat))
      F 224 b (g b) = prepareStoreMem m F b (g i) (g b) := by
    ext a
    by_cases ha : a = 225 <;> simp [readMem, prepareStoreMem, Finsupp.update_apply, ha]
  rw [writes, steps, memory] at path
  exact path

/-- Handoff to the journal writer. The logical effect is that of the
specified RAM instruction at every guest PC. The budget compares the
charged host interval to that very instruction's log cost. -/
structure Ready (P : Program) (pc F : ℕ) (g : Memory) (xs : List ℕ)
    (m : Memory) (op : Instr) (a : ℕ) (v : ℤ) (u : Memory) (fuel charge : ℕ) : Prop where
  path : Returns P pc m (pc + 10) u fuel charge {223, 224, 225, 226}
  writer : Placed P (pc + 10) logWrite
  regs : Regs F xs.length u
  image : Image F g xs u
  dest : u 223 = data F a
  value : u 224 = v
  operands : (∃ i, op = .load a i ∧ v = g (g i).toNat) ∨
    (∃ i b, op = .store i b ∧ a = (g i).toNat ∧ v = g b)
  budget : charge ≤ 183 + 5 * addressBits F + addressBits pc + 6 * instructionCost g op

theorem load_ready (placed : Placed P pc (prepareLoad pc d i ++ logWrite))
    (hf : 257 ≤ F) (regs : Regs F xs.length m) (im : Image F g xs m) :
    Ready P pc F g xs m (.load d i) d (g (g i).toNat)
      (prepareLoadMem m F d (g i) (g (g i).toNat)) (prepareFuel (g i))
      (prepareLoadCost F pc d i (g i) (g (g i).toNat)) := by
  have path := prepareLoad_returns (placed_left placed) hf regs.1 im
  refine ⟨path, placed_right placed, path.regs regs, path.image hf im,
    ?_, ?_, Or.inl ⟨i, rfl, rfl⟩, ?_⟩
  · simp [prepareLoadMem, Finsupp.update_apply]
  · simp [prepareLoadMem, indirectLoadMem, Finsupp.update_apply]
  · have cost := prepareLoadCost_le F pc d i (g i) (g (g i).toNat)
    change _ ≤ 183 + 5 * addressBits F + addressBits pc +
      6 * (1 + addressBits d + addressBits i + bits (g i) + bits (g (g i).toNat))
    omega

theorem store_ready (placed : Placed P pc (prepareStore pc i b ++ logWrite))
    (hf : 257 ≤ F) (regs : Regs F xs.length m) (im : Image F g xs m) :
    Ready P pc F g xs m (.store i b) (g i).toNat (g b)
      (prepareStoreMem m F b (g i) (g b)) (prepareFuel (g i))
      (prepareStoreCost F pc i b (g i) (g b)) := by
  have path := prepareStore_returns (placed_left placed) hf regs.1 im
  refine ⟨path, placed_right placed, path.regs regs, path.image hf im,
    ?_, ?_, Or.inr ⟨i, b, rfl, rfl, rfl⟩, ?_⟩
  · simp [prepareStoreMem, Finsupp.update_apply]
  · simp [prepareStoreMem, Finsupp.update_apply]
  · have cost := prepareStoreCost_le F pc i b (g i) (g b)
    change _ ≤ 183 + 5 * addressBits F + addressBits pc +
      6 * (1 + addressBits i + addressBits b + bits (g i) + bits (g b))
    omega

variable {op : Instr} {a k c : ℕ} {v : ℤ} {u : Memory}

theorem Ready.effect (h : Ready P pc F g xs m op a v u k c) (q : ℕ) :
    op.exec q g = (q + 1, g.update a v) := by
  rcases h.operands with ⟨i, rfl, rfl⟩ | ⟨i, b, rfl, rfl, rfl⟩ <;> rfl

/-- Independent guest execution, including its actual log-cost clock and peak.
The host handoff has prepared exactly the address and value of this update. -/
theorem Ready.guest_step (h : Ready P pc F g xs m op a v u k c)
    {Q : Program} {s : State} (live : s.halted = false) (mem : s.mem = g)
    (fetch : Q[s.pc]? = some op) :
    step Q s = PMF.pure (s.advance (instructionCost g op) (s.pc + 1) (g.update a v) false) := by
  have det : op ≠ .halt ∧ ∀ r, op ≠ .randBit r := by
    rcases h.operands with ⟨i, rfl, _⟩ | ⟨i, b, rfl, _⟩ <;> simp
  rw [step_deterministic Q s op live fetch det.1 det.2]
  simp only [deterministicState, mem, h.effect]

/-- Actual machine state at handoff. No instruction of logWrite has run yet. -/
theorem Ready.enter
    (h : Ready P pc F g xs m op a v u k c) (s : State)
    (hp : s.pc = pc) (hm : s.mem = m) (live : s.halted = false) :
    ∃ t : State, run P k s = PMF.pure t ∧ t.pc = pc + 10 ∧ t.halted = false ∧
      t.mem = u ∧ t.time = s.time + c ∧
      t.time ≤ s.time + (183 + 5 * addressBits F + addressBits pc + 6 * instructionCost g op) ∧
      Placed P t.pc logWrite ∧ Regs F xs.length t.mem ∧ Image F g xs t.mem ∧
      t.mem 223 = data F a ∧ t.mem 224 = v ∧ Frame F s.mem t.mem ∧
      SameOutside {223, 224, 225, 226} s.mem t.mem ∧ WritePrefix P s k {223, 224, 225, 226} := by
  obtain ⟨t, path, pt, lt, mt, ct, wt⟩ := h.path.exec s hp hm live
  refine ⟨t, path, pt, lt, mt, ct, ?_, ?_, ?_⟩
  · rw [ct]
    exact Nat.add_le_add_left h.budget _
  · rw [pt]
    exact h.writer
  · rw [mt, hm]
    exact ⟨h.regs, h.image, h.dest, h.value, h.path.frame F, h.path.outside, wt⟩

end CVPRelease.Address
