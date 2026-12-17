import ExactCVP.ReleaseGuest
import RSA.RAM.Lib.Compose.Trace

/-!
# One physical journal erasure

The eight straight-line instructions have a fixed named text. Its window is
a local witness for the library interface. We account for time separately by
summing the actual instruction charges at the successive memories.
-/

namespace CVPRelease.Clear

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Decrement, form the slot, load the destination and perform both zero writes. -/
def body : Program :=
  [.sub 221 221 222, .add 225 221 221, .add 225 225 220, .add 225 225 222,
   .load 223 225, .const 226 0, .store 223 226, .store 225 226]

/-- Explicit register indices keep the text independent of the modular
numeral conversion for finite types. -/
def bodyOps : Ops :=
  let base : Fin 256 := ⟨220, by decide⟩
  let count : Fin 256 := ⟨221, by decide⟩
  let one : Fin 256 := ⟨222, by decide⟩
  let dst : Fin 256 := ⟨223, by decide⟩
  let ptr : Fin 256 := ⟨225, by decide⟩
  let zero : Fin 256 := ⟨226, by decide⟩
  [.sub count count one, .add ptr count count, .add ptr ptr base, .add ptr ptr one,
   .load dst ptr, .const zero 0, .store dst zero, .store ptr zero]

def bodyText : Text := block bodyOps

theorem body_coinFree : RSA.Machine.Primitives.coinFree (lowered bodyText) = true := rfl

theorem body_fragment (pc : ℕ) : fragment ctl (lowered bodyText) pc = body := rfl

/-- Only these four direct destinations and the two indirect targets can be written. -/
def bodyWrites (F n d : ℕ) : Finset ℕ := {221, 225, 223, 226, d, slot F n}

/-- Physical effect at counter value n+1, including all scratch registers. -/
noncomputable def eraseOne (F n : ℕ) (m : Memory) : Memory :=
  let a := slot F n
  let z := m a
  let r := ((m.update 221 (n : ℤ)).update 225 (a : ℤ)).update 223 z
  ((r.update 226 0).update z.toNat 0).update a 0

noncomputable section

/-- Charge each opcode in the memory in which it is executed. -/
def blockCharge : Ops → Memory → ℕ
  | [], _ => 0
  | op :: ops, m =>
    let i := op.lower bank 0
    instructionCost m i.instruction + blockCharge ops (i.eval m false)

theorem block_time {w : Window} {P : Program} {s t : State} {ops : Ops}
    (safe : safeBlock w ops s.mem) (live : s.halted = false)
    (place : At P s.pc (fragment ctl (lowered (block ops)) s.pc))
    (path : run P ops.length s = PMF.pure t) :
    t.time = s.time + blockCharge ops s.mem := by
  induction ops generalizing s with
  | nil =>
    have eq : t = s := (PMF.mem_support_pure_iff _ _).mp (by
      change t ∈ (run P ([] : Ops).length s).support
      rw [path, PMF.mem_support_pure_iff])
    rw [eq]
    rfl
  | cons op ops ih =>
    let c := Deterministic.atom ctl (op.lower bank 0) safe.1
    have first : run P 1 s = PMF.pure (c.result s) := c.correct P s live place.first
    rw [List.length_cons, Nat.add_comm, run_add, first, PMF.pure_bind] at path
    have tail := ih (s := c.result s) safe.2.2 (c.result_running s live) place.second path
    rw [tail, blockCharge, ← Nat.add_assoc]
    rfl

variable {F n d : ℕ} {m : Memory}

/-- Register arithmetic expressed as natural addresses before either indirection. -/
private theorem arith (F n : ℕ) :
    (n : ℤ) + n = 2 * (n : ℤ) ∧
    (2 * (n : ℤ) + F) + 1 = ↑(slot F n) := by
  unfold slot
  omega

theorem body_eval (base : 257 ≤ F) (regs : Guest.Regs F (n+1) m)
    (load : m (slot F n) = (d : ℤ)) (high : F ≤ d) :
    evalBlock bodyOps m = eraseOne F n m := by
  obtain ⟨hf, hc, ho⟩ := regs
  obtain ⟨dbl, addr⟩ := arith F n
  have hslot : 257 ≤ slot F n := by unfold slot; omega
  simp [bodyOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, hf, hc, ho,
    dbl, addr, show slot F n ≠ 221 by omega, show slot F n ≠ 225 by omega,
    load, show 225 ≠ d by omega, show 226 ≠ d by omega, eraseOne]

/-- The operand window depends only on one slot and its logged address. -/
def localWindow (F n d : ℕ) : Window := ⟨258, slot F n + d + 1, 0, by decide⟩

theorem body_safe (base : 257 ≤ F) (regs : Guest.Regs F (n+1) m)
    (load : m (slot F n) = (d : ℤ)) (high : F ≤ d) :
    safeBlock (localWindow F n d) bodyOps m := by
  obtain ⟨hf, hc, ho⟩ := regs
  obtain ⟨dbl, addr⟩ := arith F n
  have hslot : 257 ≤ slot F n := by unfold slot; omega
  let w := localWindow F n d
  have wh : w.hi = slot F n + d + 1 := rfl
  have word (i : ℕ) (h : i ≤ w.hi) : addressBits i ≤ (w.env 0).width := address_word h
  have castWord (i : ℕ) (h : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width := word i h
  have wdbl : bits (2 * (n : ℤ)) ≤ (w.env 0).width := by
    simpa using castWord (2*n) (by unfold slot at wh; omega)
  have wsum : bits (2 * (n : ℤ) + F) ≤ (w.env 0).width := by
    simpa using castWord (2*n+F) (by unfold slot at wh; omega)
  have wsucc : bits ((n : ℤ)+1) ≤ (w.env 0).width := by
    simpa using castWord (n+1) (by unfold slot at wh; omega)
  have wn := word n (by unfold slot at wh; omega)
  have wf := word F (by unfold slot at wh; omega)
  have wd := word d (by omega)
  have ws := word (slot F n) (by omega)
  have wo : bits (1 : ℤ) ≤ (w.env 0).width := word 1 (by omega)
  have wz : bits (0 : ℤ) ≤ (w.env 0).width := word 0 (by omega)
  change safeBlock w bodyOps m
  simp [safeBlock, safeOp, bodyOps, Named.Op.lower, Op.eval, Op.instruction,
    memoryAddresses, operands, Finsupp.update_apply, hf, hc, ho, dbl, addr,
    show slot F n ≠ 221 by omega, show slot F n ≠ 225 by omega,
    load, show 225 ≠ d by omega, show 226 ≠ d by omega,
    wdbl, wsum, wsucc, wn, wf, wd, ws, wo, wz]
  omega

theorem body_writes (base : 257 ≤ F) (regs : Guest.Regs F (n+1) m)
    (load : m (slot F n) = (d : ℤ)) (high : F ≤ d) :
    writesIn (bodyWrites F n d) bodyOps m := by
  obtain ⟨hf, hc, ho⟩ := regs
  obtain ⟨dbl, addr⟩ := arith F n
  have hslot : 257 ≤ slot F n := by unfold slot; omega
  simp [bodyOps, bodyWrites, writesIn, Named.Op.lower, Op.eval, Op.writeAddress,
    Finsupp.update_apply, hf, hc, ho, dbl, addr, show slot F n ≠ 221 by omega,
    show slot F n ≠ 225 by omega, load, show 225 ≠ d by omega]

/-- Exact bill. The destination address occurs in both load and store costs. -/
def bodyCost (F n d : ℕ) : ℕ :=
  162 + addressBits (n+1) + 2*addressBits n + addressBits (2*n) + addressBits F +
  addressBits (F+2*n) + 2*addressBits (slot F n) + 2*addressBits d

theorem body_charge (base : 257 ≤ F) (regs : Guest.Regs F (n+1) m)
    (load : m (slot F n) = (d : ℤ)) (high : F ≤ d) :
    blockCharge bodyOps m = bodyCost F n d := by
  obtain ⟨hf, hc, ho⟩ := regs
  obtain ⟨dbl, addr⟩ := arith F n
  have hslot : 257 ≤ slot F n := by unfold slot; omega
  have hsum : (2 * (n : ℤ) + F) = ↑(F+2*n) := by omega
  simp [bodyOps, blockCharge, Named.Op.lower, Op.eval, Op.instruction, instructionCost,
    FasterSVP.RAM.Instr.cost, Finsupp.update_apply, hf, hc, ho, dbl, addr,
    show slot F n ≠ 221 by omega, show slot F n ≠ 225 by omega,
    load, show 225 ≠ d by omega, show 226 ≠ d by omega]
  rw [hsum]
  rw [show (n : ℤ) + 1 = ↑(n+1) by omega, show 2 * (n : ℤ) = ↑(2*n) by omega]
  change 25 + addressBits (n+1) + 1 + (25 + addressBits n + addressBits n +
    (25 + addressBits (2*n) + addressBits F + (25 + addressBits (F+2*n) + 1 +
    (17 + addressBits (slot F n) + addressBits d + (9 +
    (17 + addressBits d + 0 + (17 + addressBits (slot F n) + 0))))))) = _
  unfold bodyCost
  omega

/-- Library form of the fixed macro, with no input window or scratch hypothesis. -/
theorem body_runs (base : 257 ≤ F) (regs : Guest.Regs F (n+1) m)
    (load : m (slot F n) = (d : ℤ)) (high : F ≤ d) :
    Runs (localWindow F n d) bodyText m 8 (bodyWrites F n d)
      (fun u => u = eraseOne F n m) :=
  Runs.block bodyOps (body_safe base regs load high) (body_writes base regs load high)
    (body_eval base regs load high)

/-- Prefix safety at the full eight steps, for every caller placement. -/
theorem body_prefix (base : 257 ≤ F) (regs : Guest.Regs F (n+1) m)
    (load : m (slot F n) = (d : ℤ)) (high : F ≤ d) :
    PrefixIn bodyText m 8 (bodyWrites F n d) :=
  prefixIn_block bodyOps (body_safe base regs load high) (body_writes base regs load high)

theorem eraseOne_regs (base : 257 ≤ F) (regs : Guest.Regs F (n+1) m)
    (load : m (slot F n) = (d : ℤ)) (high : F ≤ d) :
    Guest.Regs F n (eraseOne F n m) := by
  obtain ⟨_, _, _, _, rfl, frame, _⟩ := body_runs base regs load high
  have hslot : 257 ≤ slot F n := by unfold slot; omega
  refine ⟨(frame 220 ?_).trans regs.1, ?_, (frame 222 ?_).trans regs.2.2⟩
  · simp [bodyWrites]; omega
  · simp [eraseOne, Finsupp.update_apply, load, show 221 ≠ d by omega,
      show 221 ≠ slot F n by omega]
  · simp [bodyWrites]; omega

/-- Placed execution of the body with the exact time and actual write prefix. -/
theorem run_body {P : Program} {s : State} (base : 257 ≤ F)
    (regs : Guest.Regs F (n+1) s.mem) (load : s.mem (slot F n) = (d : ℤ)) (high : F ≤ d)
    (live : s.halted = false) (place : Placed P s.pc body) :
    ∃ t : State, run P 8 s = PMF.pure t ∧ t.halted = false ∧ t.pc = s.pc + 8 ∧
      t.mem = eraseOne F n s.mem ∧ t.time = s.time + bodyCost F n d ∧
      WritePrefix P s 8 (bodyWrites F n d) := by
  have safe := body_safe base regs load high
  have atBody : At P s.pc (fragment ctl (lowered bodyText) s.pc) := by
    rw [body_fragment]
    exact place
  obtain ⟨t, mem, pc, running, span⟩ := Steps.block bodyOps safe s rfl
  have path := (span P live atBody _ le_rfl).run
  have cost := block_time safe live atBody path
  rw [body_charge base regs load high] at cost
  exact ⟨t, path, running live, pc, mem.trans (body_eval base regs load high), cost,
    body_prefix base regs load high P s rfl live atBody⟩

end
end CVPRelease.Clear
