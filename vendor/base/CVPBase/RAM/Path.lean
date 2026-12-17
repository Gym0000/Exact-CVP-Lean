/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.Compat

/-!
# Bounded fragments of a log-cost RAM program

A path witnesses the instructions fetched at their actual positions. It
can contain only deterministic operations with writes in the allowed prefix.
The endpoint can be a caller's next instruction. The path does not halt.
-/

@[expose] public section

namespace CVPBase.RAM
open CVPMachine.Algorithm

/-- A static check for direct writes below `limit`. Indirect stores require
the separate pointer and bounds proofs in `Path.store`. -/
def permitted (limit : ℕ) : Instr → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _
  | .emod d _ _ | .load d _ => decide (d < limit)
  | .jmpPos _ _ => true
  | .store _ _ | .randBit _ | .halt => false

/-- Certified path with exact instruction count and per-instruction cost bound. -/
inductive Path (P : Program) (limit rate : ℕ) :
    ℕ → Memory → ℕ → Memory → ℕ → Prop where
  /-- One fetched instruction with its effect, write restriction and actual charge. -/
  | one {pc m pc' m' i}
      (fetch : P[pc]? = some i) (ok : permitted limit i = true)
      (effect : i.exec pc m = (pc', m')) (cost : i.cost m ≤ rate) :
      Path P limit rate pc m pc' m' 1
  /-- An indirect store to a known address inside the writable prefix.
  The pointer equality rules out negative pointers that would truncate to zero. -/
  | store {pc : ℕ} {m : Memory} {p src dst : ℕ}
      (fetch : P[pc]? = some (.store p src)) (ptr : m p = ↑dst) (bound : dst < limit)
      (cost : instructionCost m (.store p src) ≤ rate) :
      Path P limit rate pc m (pc + 1) (m.update dst (m src)) 1
  /-- Compose two paths at the same intermediate program counter and memory. -/
  | seq {a b c m n o j k} :
      Path P limit rate a m b n j → Path P limit rate b n c o k →
      Path P limit rate a m c o (j + k)

namespace Path
variable {P : Program} {limit rate pc pc' k : ℕ} {m m' : Memory}

/-- One fetched addition in a register bank with at most 32 cells.
All three direct addresses cost at most five bits each. The write limit
may be smaller than the readable bank. Both input values are read before
the update, including when a source aliases the destination. -/
theorem add_reg {d i j bank w : ℕ} {x y : ℤ}
    (op : P[pc]? = some (.add d i j)) (hd : d < limit) (hl : limit ≤ bank)
    (hi : i < bank) (hj : j < bank) (small : bank ≤ 32)
    (left : m i = x) (right : m j = y) (hx : bits x ≤ w) (hy : bits y ≤ w)
    (budget : 16 + 2 * w ≤ rate) :
    Path P limit rate pc m (pc + 1) (m.update d (x + y)) 1 := by
  refine .one op (by simp [permitted, hd]) ?_ ?_
  · simp only [CVPMachine.RAM.Instr.exec, left, right]
  · change 1 + d.size + i.size + j.size + bits (m i) + bits (m j) ≤ rate
    rw [left, right]
    have addr (a : ℕ) (h : a < bank) : a.size ≤ 5 := Nat.size_le.mpr (h.trans_le small)
    have := addr d (hd.trans_le hl)
    have := addr i hi
    have := addr j hj
    omega

/-- Memory outside the reserved registers survives each segment. -/
theorem frame (h : Path P limit rate pc m pc' m' k) {a : ℕ} (ha : limit ≤ a) :
    m' a = m a := by
  induction h with
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | store _ _ bound _ =>
    rw [Finsupp.update_apply, ite_eq_right (ne_of_gt (bound.trans_le ha))]
  | @one u b v c i _ ok e _ =>
    have eq : (i.exec u b).2 = c := congrArg Prod.snd e
    rw [← eq]
    cases i <;> simp [permitted] at ok <;>
      simp [CVPMachine.RAM.Instr.exec, Finsupp.update_apply] <;> omega

/-- Run the same host program from arbitrary accumulated time and space counters. -/
theorem run_eq (h : Path P limit rate pc m pc' m' k)
    (s : State) (hp : s.pc = pc) (hm : s.mem = m) (hs : s.halted = false) :
    ∃ t, run P k s = PMF.pure t ∧ t.pc = pc' ∧ t.mem = m' ∧
      t.halted = false ∧ t.time ≤ s.time + k * rate := by
  induction h generalizing s with
  | @one a b c d i fetch ok e cost =>
    subst a b
    have nh : i ≠ .halt := by rintro rfl; simp [permitted] at ok
    have nr : ∀ j, i ≠ .randBit j := by rintro j rfl; simp [permitted] at ok
    refine ⟨_, (run_one P s).trans (step_deterministic P s i hs fetch nh nr), ?_⟩
    simp only [deterministicState, e, CVPMachine.RAM.State.advance, one_mul, instructionCost]
    exact ⟨trivial, trivial, trivial, Nat.add_le_add_left cost _⟩
  | @store a b p src dst fetch ptr _ cost =>
    subst a b
    refine ⟨_, (run_one P s).trans (step_deterministic P s (.store p src) hs fetch
      (by simp) (by simp)), ?_⟩
    simp only [deterministicState, CVPMachine.RAM.Instr.exec, ptr, Int.toNat_natCast,
      CVPMachine.RAM.State.advance, one_mul]
    exact ⟨trivial, trivial, trivial, Nat.add_le_add_left cost _⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨u, hu, a, b, c, d⟩ := ih₁ s hp hm hs
    obtain ⟨t, ht, f, g, k', l⟩ := ih₂ u a b c
    refine ⟨t, ?_, f, g, k', ?_⟩
    · rw [run_add, hu, PMF.pure_bind, ht]
    · rw [Nat.add_mul]
      omega

/-- A caller can reserve a larger register file around the fragment. -/
theorem widen (h : Path P limit rate pc m pc' m' k) {r : ℕ} (hr : limit ≤ r) :
    Path P r rate pc m pc' m' k := by
  induction h with
  | seq _ _ first second => exact first.seq second
  | store fetch ptr bound cost => exact .store fetch ptr (bound.trans_le hr) cost
  | @one _ _ _ _ i fetch ok effect cost =>
    refine .one fetch ?_ effect cost
    cases i <;> simp [permitted] at ok ⊢ <;> omega

/-- Raise the charge bound to a common rate before composing different fragments. -/
theorem mono_rate (h : Path P limit rate pc m pc' m' k) {r : ℕ} (hr : rate ≤ r) :
    Path P limit r pc m pc' m' k := by
  induction h with
  | one fetch ok effect cost => exact .one fetch ok effect (cost.trans hr)
  | store fetch ptr bound cost => exact .store fetch ptr bound (cost.trans hr)
  | seq _ _ first second => exact first.seq second

/-- Include the actual halt instruction in a complete run from initial memory.
Extra observation fuel is harmless only because the program has halted. -/
theorem halt (h : Path P limit rate 0 m pc' m' k) (last : P[pc']? = some .halt)
    {fuel : ℕ} (room : k + 1 ≤ fuel) :
    ∃ t, run P fuel (init m) = PMF.pure t ∧ t.halted = true ∧ t.mem = m' ∧
      t.time ≤ k * rate + 1 ∧ t.peak ≤ space m + 2 * t.time := by
  obtain ⟨s, law, pos, mem, live, time⟩ := h.run_eq (init m) rfl rfl rfl
  let t := s.advance 1 s.pc s.mem true
  have short : run P (k + 1) (init m) = PMF.pure t := by
    rw [run_add, law, PMF.pure_bind, run_one]
    exact step_halt P s live (by rw [pos, last])
  have full : run P fuel (init m) = PMF.pure t := by
    refine (run_fuel_independent P (init m) room ?_).trans short
    intro r hr
    rw [short, PMF.mem_support_pure_iff] at hr
    subst r
    rfl
  have peak := peak_le_input_plus_twice_time P fuel m t (by rw [full]; simp)
  refine ⟨t, full, rfl, mem, ?_, peak⟩
  change s.time + 1 ≤ _
  simpa [init, CVPMachine.RAM.init] using Nat.add_le_add_right time 1

end Path
end CVPBase.RAM
