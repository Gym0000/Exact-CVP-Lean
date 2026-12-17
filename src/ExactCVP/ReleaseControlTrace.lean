import ExactCVP.ReleaseControlPadding

/-!
# Physical execution of the two control blocks

Both outgoing transfers use the absolute target in the fetched opcode.
The branch tests the signed operand loaded into 226. The halt block tests
the ABI constant in 222 and returns to the caller with the host still live.
-/

namespace CVPRelease.Control
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib.Compose
open Guest Simulation

variable {H G : Program} {pc target base F a j : ℕ} {m g : Memory} {xs : List ℕ}
  {z : Mark} {s : State}

/-- Three operand instructions and the absolute test, then twelve constants
only on fall-through. -/
def jumpTicks (v : ℤ) : ℕ := if 0 < v then 4 else 16

def jumpCost (F a target : ℕ) (v : ℤ) : ℕ :=
  Address.readCost F a v + (9 + addressBits target + bits v) +
    (if 0 < v then 0 else 9 * 12)

def jumpWrites (v : ℤ) : Finset ℕ :=
  if 0 < v then {225, 226} else {225, 226} ∪ {239}

noncomputable def jumpMem (m : Memory) (F a : ℕ) (v : ℤ) : Memory :=
  let u := Address.readMem m F 226 a v
  if 0 < v then u else u.update 239 0

theorem jumpTicks_le (v : ℤ) : jumpTicks v ≤ 16 := by
  unfold jumpTicks
  split <;> decide

theorem jumpWrites_bank (v : ℤ) (r : ℕ) (hr : r ∈ jumpWrites v) :
    223 ≤ r ∧ r < 240 := by
  unfold jumpWrites at hr
  split at hr <;> simp at hr <;> omega

/-- The direct read and test together leave the scratch address and the
signed operand visible, regardless of which PC is selected. -/
theorem read_test_returns (read : Placed H pc (Address.readDirect 226 a))
    (test : H[pc + 3]? = some (.jmpPos 226 target)) (high : 257 ≤ F)
    (reg : m 220 = F) (im : Image F g xs m) :
    Address.Returns H pc m (if 0 < g a then target else pc + 4)
      (Address.readMem m F 226 a (g a)) 4
      (Address.readCost F a (g a) + (9 + addressBits target + bits (g a))) {225, 226} := by
  have first := Address.readDirect_returns read (by simp) high reg im
  have last := Address.jump_step test (Address.readMem m F 226 a (g a))
  have value : Address.readMem m F 226 a (g a) 226 = g a := by simp [Address.readMem]
  rw [value] at last
  have both := first.seq last
  rw [Finset.union_empty] at both
  exact both

/-- The return transfer costs one instruction, the eight bits of register
222, the bit of its value, and the full width of the absolute target. -/
theorem return_jump (test : H[pc]? = some (.jmpPos 222 target)) (one : m 222 = 1) :
    Address.Returns H pc m target m 1 (10 + addressBits target) ∅ := by
  have h : Address.Returns H pc m (if 0 < m 222 then target else pc + 1) m 1
      (9 + addressBits target + bits (m 222)) ∅ :=
    Address.Returns.one test (by simp) (by simp) (by simp) (by simp [writeTarget])
  rw [one, ite_eq_left (by decide), show bits 1 = 1 from rfl,
    show 9 + addressBits target + 1 = 10 + addressBits target by omega] at h
  exact h

/-- The exact physical trace, including the smaller write set on a taken
branch. A backward transfer and a transfer to the current block both end
immediately after the test. -/
theorem jmpPos_exec (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some (.jmpPos a j)) :
    let v := z.guest.mem a
    let dst := location base G j
    ∃ t : State, run H (jumpTicks v) s = PMF.pure t ∧
      t.pc = (if 0 < v then dst else s.pc + 16) ∧ t.halted = false ∧
      t.mem = jumpMem s.mem F a v ∧ t.time = s.time + jumpCost F a dst v ∧
      SameOutside (jumpWrites v) s.mem t.mem ∧ WritePrefix H s (jumpTicks v) (jumpWrites v) := by
  obtain ⟨read, test, pad⟩ := jmpPos_layout pl fetch
  rw [← h.pc_live live fetch] at read test pad
  have body := read_test_returns read test h.high h.regs.1 h.image
  obtain ⟨u, path, pu, lu, mu, cu, wu⟩ := body.exec s rfl rfl h.live
  have fr : SameOutside {225, 226} s.mem u.mem := by rw [mu]; exact body.outside
  by_cases pos : 0 < z.guest.mem a
  · rw [ite_eq_left pos] at pu
    simp only [jumpTicks, jumpCost, jumpWrites, jumpMem, ite_eq_left pos, Nat.add_zero]
    exact ⟨u, path, pu, lu, mu, cu, fr, wu⟩
  · rw [ite_eq_right pos] at pu
    rw [← pu] at pad
    obtain ⟨t, tail, pt, lt, mt, ct, ft, wt⟩ := pad_exec pad lu
    simp only [jumpTicks, jumpCost, jumpWrites, jumpMem, ite_eq_right pos]
    refine ⟨t, ?_, ?_, lt, ?_, ?_, fr.union_trans ft, ?_⟩
    · change run H (4 + 12) s = PMF.pure t
      rw [run_add, path, PMF.pure_bind, tail]
    · rw [pt, pu]
    · rw [ite_eq_right (by decide : ¬12 = 0), mu] at mt
      exact mt
    · rw [ct, cu, Nat.add_assoc]
    · exact writePrefix_append path (writePrefix_mono wu Finset.subset_union_left)
        (writePrefix_mono wt Finset.subset_union_right)

/-- The halt block takes the transfer on the first tick. None of its
fifteen padding instructions executes. -/
theorem halt_exec (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some .halt) :
    ∃ t : State, run H 1 s = PMF.pure t ∧ t.pc = boundary base G.length ∧
      t.halted = false ∧ t.mem = s.mem ∧
      t.time = s.time + (10 + addressBits (boundary base G.length)) ∧
      SameOutside ∅ s.mem t.mem ∧ WritePrefix H s 1 ∅ := by
  have body := return_jump (halt_layout pl fetch) h.regs.2.2
  obtain ⟨t, path, pt, lt, mt, ct, wt⟩ := body.exec s (h.pc_live live fetch) rfl h.live
  exact ⟨t, path, pt, lt, mt, ct, by rw [mt]; exact SameOutside.refl _ _, wt⟩

end CVPRelease.Control
