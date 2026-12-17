import ExactCVP.ReleaseClearMacro

/-!
# Placed countdown on physical addresses

The two unconditional transfers use the existing one in register 222.
In particular there is no compiler control write to address 256.
-/

namespace CVPRelease.Clear

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered (test_run)
open RSA.RAM.Lib.Compose

/-- At offset zero branch to the body or fall through to the exit transfer. -/
def code (pc : ℕ) : Program :=
  [.jmpPos 221 (pc+2), .jmpPos 222 (pc+11)] ++ body ++ [.jmpPos 222 pc]

theorem code_length (pc : ℕ) : (code pc).length = 11 := rfl

variable {F n d pc : ℕ} {m : Memory} {P : Program} {s t u : State} {E : Finset ℕ}

/-- Link the absolute jumps directly at the end of an arbitrary caller prefix. -/
theorem placed_code (before after : Program) :
    Placed (before ++ code before.length ++ after) before.length (code before.length) := by
  intro j hj
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem code_parts (place : Placed P pc (code pc)) :
    P[pc]? = some (.jmpPos 221 (pc+2)) ∧ P[pc+1]? = some (.jmpPos 222 (pc+11)) ∧
    Placed P (pc+2) body ∧ P[pc+10]? = some (.jmpPos 222 pc) := by
  have h : At P pc
      (([.jmpPos 221 (pc+2), .jmpPos 222 (pc+11)] ++ body) ++ [.jmpPos 222 pc]) :=
    place
  exact ⟨place 0 (by rw [code_length]; decide), place 1 (by rw [code_length]; decide),
    h.left.right, place 10 (by rw [code_length]; decide)⟩

/-- A deterministic live interval with its exact time and prefix of writes. -/
structure Path (P : Program) (s t : State) (k cost : ℕ) (E : Finset ℕ) : Prop where
  run_eq : run P k s = PMF.pure t
  live : t.halted = false
  time : t.time = s.time + cost
  writes : WritePrefix P s k E

namespace Path

theorem join {k j c b : ℕ} (h : Path P s t k c E) (g : Path P t u j b E) :
    Path P s u (k+j) (c+b) E where
  run_eq := by rw [run_add, h.run_eq, PMF.pure_bind, g.run_eq]
  live := g.live
  time := by rw [g.time, h.time, Nat.add_assoc]
  writes := writePrefix_append h.run_eq h.writes g.writes

theorem enlarge {k c : ℕ} {D : Finset ℕ} (h : Path P s t k c E) (sub : E ⊆ D) :
    Path P s t k c D :=
  ⟨h.run_eq, h.live, h.time, writePrefix_mono h.writes sub⟩

theorem frame {k c : ℕ} (h : Path P s t k c E) : SameOutside E s.mem t.mem :=
  h.writes.frame k le_rfl t (by rw [h.run_eq, PMF.mem_support_pure_iff])

theorem jump {r target value : ℕ} (live : s.halted = false)
    (fetch : P[s.pc]? = some (.jmpPos r target)) (reg : s.mem r = (value : ℤ)) :
    Path P s (testState r target s) 1
      (1 + addressBits r + addressBits target + addressBits value) E := by
  refine ⟨test_run live fetch, rfl, ?_, ?_⟩
  · change s.time + (1 + addressBits r + addressBits target + bits (s.mem r)) = _
    rw [reg]
    rfl
  · intro j hj v hv _ i op a hit
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
    obtain rfl : i = .jmpPos r target := Option.some.inj (op.symm.trans fetch)
    cases hit

end Path

/-- Cost of the last failed test and the exit jump. -/
def exitCost (pc : ℕ) : ℕ := (9 + addressBits (pc+2) + 0) + (9 + addressBits (pc+11) + 1)

/-- A successful test, all eight body instructions, and the back edge. -/
def roundCost (F n pc d : ℕ) : ℕ :=
  9 + addressBits (pc+2) + addressBits (n+1) + bodyCost F n d + (9 + addressBits pc + 1)

theorem run_exit (live : s.halted = false) (place : Placed P pc (code pc))
    (start : s.pc = pc) (regs : Regs F 0 s.mem) :
    ∃ t, Path P s t 2 (exitCost pc) E ∧ t.pc = pc + 11 ∧ t.mem = s.mem := by
  obtain ⟨head, leave, _, _⟩ := code_parts place
  let v := testState 221 (pc+2) s
  have a : Path P s v 1 (9 + addressBits (pc+2) + 0) E :=
    Path.jump live (by rw [start]; exact head) regs.2.1
  have vp : v.pc = pc+1 := by simp [v, testState_pc, regs.2.1, start]
  have vo : v.mem 222 = (1 : ℤ) := regs.2.2
  have b : Path P v (testState 222 (pc+11) v) 1 (9 + addressBits (pc+11) + 1) E :=
    Path.jump (value := 1) a.live (by rw [vp]; exact leave) vo
  exact ⟨_, a.join b, by simp [testState_pc, vo], rfl⟩

theorem run_round (base : 257 ≤ F) (live : s.halted = false) (place : Placed P pc (code pc))
    (start : s.pc = pc) (regs : Regs F (n+1) s.mem)
    (load : s.mem (slot F n) = (d : ℤ)) (high : F ≤ d) :
    ∃ t, Path P s t 10 (roundCost F n pc d) (bodyWrites F n d) ∧
      t.pc = pc ∧ t.mem = eraseOne F n s.mem ∧ Regs F n t.mem := by
  obtain ⟨head, _, bodyAt, back⟩ := code_parts place
  let v := testState 221 (pc+2) s
  have a : Path P s v 1 (9 + addressBits (pc+2) + addressBits (n+1)) (bodyWrites F n d) :=
    Path.jump live (by rw [start]; exact head) regs.2.1
  have vp : v.pc = pc+2 := by
    rw [show v = testState 221 (pc+2) s from rfl, testState_pc, regs.2.1, ite_eq_left (by omega)]
  obtain ⟨y, path, running, yp, ym, cost, pre⟩ :=
    run_body (s := v) base regs load high a.live (by rw [vp]; exact bodyAt)
  have b : Path P v y 8 (bodyCost F n d) (bodyWrites F n d) := ⟨path, running, cost, pre⟩
  have yr : Regs F n y.mem := by rw [ym]; exact eraseOne_regs base regs load high
  have c : Path P y (testState 222 pc y) 1 (9 + addressBits pc + 1) (bodyWrites F n d) :=
    Path.jump (value := 1) running (by rw [yp, vp]; exact back) yr.2.2
  exact ⟨_, (a.join b).join c, by simp [testState_pc, yr.2.2], ym, yr⟩

/-- Physical recursion, with no guest, list or abstract interpreter as input. -/
noncomputable def erase (F : ℕ) : ℕ → Memory → Memory
  | 0, m => m
  | n+1, m => erase F n (eraseOne F n m)

/-- Each recorded address is outside the caller and avoids the still unread slots.
There is no requirement that two destinations differ. -/
def Journal (F n : ℕ) (D : ℕ → ℕ) (m : Memory) : Prop :=
  ∀ j < n, m (slot F j) = (D j : ℤ) ∧ F ≤ D j ∧ ∀ i < j, D j ≠ slot F i

/-- Finite footprint of all the executed stores, including direct writes. -/
def writes (F n : ℕ) (D : ℕ → ℕ) : Finset ℕ :=
  (Finset.range n).biUnion fun j => bodyWrites F j (D j)

/-- Exact time, including both jumps on the exit path. -/
def bill (F n pc : ℕ) (D : ℕ → ℕ) : ℕ :=
  exitCost pc + ∑ j ∈ Finset.range n, roundCost F j pc (D j)

def steps (n : ℕ) : ℕ := 10*n + 2

variable {D : ℕ → ℕ}

theorem Journal.pop {v : Memory} (base : 257 ≤ F) (h : Journal F (n+1) D m)
    (fr : SameOutside (bodyWrites F n (D n)) m v) : Journal F n D v := by
  intro j hj
  have ne := (h n (by omega)).2.2 j hj
  have away : slot F j ∉ bodyWrites F n (D n) := by
    simp only [bodyWrites, Finset.mem_insert, Finset.mem_singleton]
    unfold slot at *
    omega
  rw [fr _ away]
  exact h j (by omega)

theorem writes_frame {v : Memory} (h : Journal F n D m)
    (fr : SameOutside (writes F n D) m v) : Frame F m v := by
  intro a ha own
  apply fr
  intro hit
  obtain ⟨j, hj, hw⟩ := Finset.mem_biUnion.mp hit
  have high := (h j (Finset.mem_range.mp hj)).2.1
  simp only [bodyWrites, Finset.mem_insert, Finset.mem_singleton, slot] at hw
  omega

theorem writes_succ (F n : ℕ) (D : ℕ → ℕ) :
    writes F (n+1) D = bodyWrites F n (D n) ∪ writes F n D := by
  rw [writes, Finset.range_add_one, Finset.biUnion_insert]
  rfl

/-- Count down using the fixed placed program. The same physical addresses
index the time sum and the footprint throughout the induction. -/
theorem run_physical (base : 257 ≤ F) (live : s.halted = false)
    (place : Placed P pc (code pc)) (start : s.pc = pc)
    (regs : Regs F n s.mem) (h : Journal F n D s.mem) :
    ∃ t, Path P s t (steps n) (bill F n pc D) (writes F n D) ∧
      t.pc = pc + 11 ∧ t.mem = erase F n s.mem ∧ Regs F 0 t.mem ∧
      SameOutside (writes F n D) s.mem t.mem ∧ Frame F s.mem t.mem := by
  induction n generalizing s with
  | zero =>
    obtain ⟨t, path, out, mem⟩ := run_exit (E := writes F 0 D) live place start regs
    refine ⟨t, ?_, out, mem, mem.symm ▸ regs, path.frame, writes_frame h path.frame⟩
    simpa [steps, bill] using path
  | succ n ih =>
    obtain ⟨load, high, _⟩ := h n (Nat.lt_succ_self _)
    obtain ⟨v, one, back, vm, vr⟩ := run_round base live place start regs load high
    obtain ⟨t, rest, out, tm, tr, _, _⟩ := ih one.live back vr (h.pop base one.frame)
    have path : Path P s t (steps (n+1)) (bill F (n+1) pc D) (writes F (n+1) D) := by
      rw [writes_succ, show steps (n+1) = 10 + steps n by unfold steps; omega,
        show bill F (n+1) pc D = roundCost F n pc (D n) + bill F n pc D by
          rw [bill, bill, Finset.sum_range_succ]; omega]
      exact (one.enlarge Finset.subset_union_left).join (rest.enlarge Finset.subset_union_right)
    exact ⟨t, path, out, by rw [tm, vm, erase], tr, path.frame, writes_frame h path.frame⟩

/-! ## Summing actual instruction costs -/

/-- Only the loop overhead uses uniform widths. -/
def scale (F n pc : ℕ) : ℕ :=
  1 + addressBits F + addressBits n + addressBits pc

/-- The contribution from the journal is summed with multiplicity. -/
def physicalBits (n : ℕ) (D : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (addressBits (D j) + 1)

theorem bits_add_le (a b : ℕ) :
    addressBits (a+b) ≤ addressBits a + addressBits b + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have ha : a < 2^(addressBits a + addressBits b) :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hb : b < 2^(addressBits a + addressBits b) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  omega

theorem slot_bits_le {j : ℕ} (lt : j < n) :
    addressBits (slot F j) ≤ addressBits F + addressBits n + 2 := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have hf : F < 2^(addressBits F + addressBits n) :=
    (Nat.lt_size_self F).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hn : n < 2^(addressBits F + addressBits n) :=
    (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  unfold slot
  omega

theorem roundCost_le {j : ℕ} (lt : j < n) :
    roundCost F j pc d ≤ 200 * scale F n pc + 2 * (addressBits d + 1) := by
  have next : addressBits (j+1) ≤ addressBits n := Nat.size_le_size lt
  have count : addressBits j ≤ addressBits n := Nat.size_le_size lt.le
  have twice : addressBits (2*j) ≤ addressBits (slot F j) :=
    Nat.size_le_size (by unfold slot; omega)
  have sum : addressBits (F+2*j) ≤ addressBits (slot F j) := Nat.size_le_size (Nat.le_succ _)
  have slotBound := slot_bits_le (F := F) lt
  have target : addressBits (pc+2) ≤ addressBits pc + 2 + 1 := bits_add_le pc 2
  unfold roundCost bodyCost scale
  omega

theorem exitCost_le (F n pc : ℕ) : exitCost pc ≤ 200 * scale F n pc := by
  have target : addressBits (pc+2) ≤ addressBits pc + 2 + 1 := bits_add_le pc 2
  have exit : addressBits (pc+11) ≤ addressBits pc + 4 + 1 := bits_add_le pc 11
  unfold exitCost scale
  omega

theorem steps_le_bill (F n pc : ℕ) (D : ℕ → ℕ) : steps n ≤ bill F n pc D := by
  have h : (∑ _j ∈ Finset.range n, 10) ≤ ∑ j ∈ Finset.range n, roundCost F j pc (D j) :=
    Finset.sum_le_sum fun _ _ => by unfold roundCost; omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  rw [steps, Nat.mul_comm, bill]
  unfold exitCost
  omega

/-- The possibly huge address in a journal cell is charged exactly locally. -/
theorem bill_le (F n pc : ℕ) (D : ℕ → ℕ) :
    bill F n pc D ≤ 200 * ((n+1) * scale F n pc) + 2 * physicalBits n D := by
  calc
    _ ≤ 200 * scale F n pc + ∑ j ∈ Finset.range n,
        (200 * scale F n pc + 2 * (addressBits (D j) + 1)) :=
      Nat.add_le_add (exitCost_le F n pc)
        (Finset.sum_le_sum fun _ hj => roundCost_le (Finset.mem_range.mp hj))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, physicalBits]
      ring

end CVPRelease.Clear
