import ExactCVP.ReleaseExportLoop

/-!
# Signed length checks and header stores

None of the header blocks needs an initialized temporary or an initialized
output cell. The only indirect read here uses the base register itself.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {F out cap pc : ℕ} {g m : Memory} {xs : List ℕ} {P : Program} {s : State}

def probeCost (F cap : ℕ) (z : ℤ) : ℕ :=
  (17 + addressBits F + bits z) + (9 + ((25 + 0 + bits z) + (25 + bits z + addressBits cap)))

def countCost (logLen : ℕ) (z : ℤ) : ℕ := 25 + bits z + addressBits logLen

def acceptCost (out : ℕ) (z : ℤ) : ℕ := 10 + (17 + addressBits out + bits z)
def rejectCost (out : ℕ) : ℕ := 17 + addressBits out + 0

theorem probe_writes (out : ℕ) (m : Memory) : writesIn (writes out 0) probeOps m := by
  simp [probeOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]

theorem probe_charge (h : Input F out cap g xs m) :
    Address.blockCharge probeOps m = probeCost F cap (g 0) := by
  have val : m F = g 0 := h.image.values 0
  simp [probeOps, Address.blockCharge, Named.Op.lower, Op.instruction, Op.eval,
    instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply, h.regs.1, h.limit, val]
  rfl

theorem probe_touches (h : Input F out cap g xs m) : touches F probeOps m = [F] := by
  have hf := h.base
  simp [probeOps, touches, high, memoryAddresses, Named.Op.lower, Op.instruction, h.regs.1,
    show ¬ F ≤ 217 by omega, show ¬ F ≤ 220 by omega, show ¬ F ≤ 223 by omega,
    show ¬ F ≤ 224 by omega, show ¬ F ≤ 225 by omega, show ¬ F ≤ 226 by omega]

theorem probe_eval (h : Input F out cap g xs m) :
    evalBlock probeOps m 223 = g 0 ∧ evalBlock probeOps m 224 = 0 ∧
    evalBlock probeOps m 225 = 0 - g 0 ∧ evalBlock probeOps m 226 = g 0 - cap := by
  have val : m F = g 0 := h.image.values 0
  simp [probeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.regs.1,
    h.limit, val]

theorem run_probe (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc)
    (h : Input F out cap g xs s.mem) :
    ∃ t, Trip F P s t 4 (probeCost F cap (g 0)) (writes out 0) [F] ∧
      t.pc = pc+4 ∧ t.mem 223 = g 0 ∧ t.mem 224 = 0 ∧ t.mem 225 = 0 - g 0 ∧
      t.mem 226 = g 0 - cap := by
  obtain ⟨t, path, stop, mem⟩ :=
    run_block probe_fixed (probe_writes out _) live start pl.probe F
  rw [probe_charge h, probe_touches h] at path
  exact ⟨t, path, stop, by rw [mem]; exact probe_eval h⟩

theorem count_writes (out : ℕ) (m : Memory) : writesIn (writes out 0) countOps m := by
  simp [countOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]

theorem run_count (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+6)
    (h : Input F out cap g xs s.mem) (len : s.mem 223 = g 0) (status : s.mem 224 = 0) :
    ∃ t, Trip F P s t 1 (countCost xs.length (g 0)) (writes out 0) [] ∧
      t.pc = pc+7 ∧ t.mem 223 = g 0 ∧ t.mem 224 = 0 ∧ t.mem 227 = g 0 - xs.length := by
  obtain ⟨t, path, stop, mem⟩ :=
    run_block count_fixed (count_writes out _) live start pl.count F
  have hf := h.base
  have time : Address.blockCharge countOps s.mem = countCost xs.length (g 0) := by
    simp [countOps, Address.blockCharge, Named.Op.lower, Op.instruction, instructionCost,
      FasterSVP.RAM.Instr.cost, len, h.regs.2.1]
    rfl
  have tr : touches F countOps s.mem = [] := by
    simp [countOps, touches, high, memoryAddresses, Named.Op.lower, Op.instruction,
      show ¬ F ≤ 221 by omega, show ¬ F ≤ 223 by omega, show ¬ F ≤ 227 by omega]
  rw [time, tr] at path
  refine ⟨t, path, stop, ?_⟩
  simp [mem, countOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, len,
    status, h.regs.2.1]

theorem accept_writes (h : Input F out cap g xs m) :
    writesIn (writes out 0) acceptOps m := by
  simp [acceptOps, writesIn, Named.Op.lower, Op.eval, Finsupp.update_apply, Op.writeAddress,
    h.dst, mem_writes]

theorem run_accept (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+8)
    (h : Input F out cap g xs s.mem) (len : s.mem 223 = g 0) :
    ∃ t, Trip F P s t 2 (acceptCost out (g 0)) (writes out 0) [] ∧
      t.pc = pc+10 ∧ t.mem 223 = g 0 ∧ t.mem 224 = 1 ∧ t.mem out = g 0 := by
  obtain ⟨t, path, stop, mem⟩ :=
    run_block accept_fixed (accept_writes h) live start pl.accept F
  have hf := h.base
  have low := h.low
  have room := h.room
  have time : Address.blockCharge acceptOps s.mem = acceptCost out (g 0) := by
    simp [acceptOps, Address.blockCharge, Named.Op.lower, Op.instruction, Op.eval,
      instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply, h.dst, len]
    rfl
  have tr : touches F acceptOps s.mem = [] := by
    simp [acceptOps, touches, high, memoryAddresses, Named.Op.lower, Op.instruction,
      Op.eval, Finsupp.update_apply, h.dst, show ¬ F ≤ 216 by omega, show ¬ F ≤ 223 by omega,
      show ¬ F ≤ 224 by omega, show ¬ F ≤ out by omega]
  rw [time, tr] at path
  refine ⟨t, path, stop, ?_⟩
  simp [mem, acceptOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.dst, len,
    show 223 ≠ out by omega, show 224 ≠ out by omega]

theorem reject_writes (h : Input F out cap g xs m) :
    writesIn (writes out 0) rejectOps m := by
  simp [rejectOps, writesIn, Named.Op.lower, Op.writeAddress, h.dst, mem_writes]

theorem run_reject (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+19)
    (h : Input F out cap g xs s.mem) (status : s.mem 224 = 0) :
    ∃ t, Trip F P s t 1 (rejectCost out) (writes out 0) [] ∧
      t.pc = pc+20 ∧ t.mem 224 = 0 ∧ t.mem out = 0 := by
  obtain ⟨t, path, stop, mem⟩ :=
    run_block reject_fixed (reject_writes h) live start pl.reject F
  have hf := h.base
  have low := h.low
  have room := h.room
  have time : Address.blockCharge rejectOps s.mem = rejectCost out := by
    simp [rejectOps, Address.blockCharge, Named.Op.lower, Op.instruction, instructionCost,
      FasterSVP.RAM.Instr.cost, h.dst, status]
    rfl
  have tr : touches F rejectOps s.mem = [] := by
    simp [rejectOps, touches, high, memoryAddresses, Named.Op.lower, Op.instruction,
      h.dst, show ¬ F ≤ 216 by omega, show ¬ F ≤ 224 by omega, show ¬ F ≤ out by omega]
  rw [time, tr] at path
  refine ⟨t, path, stop, ?_⟩
  simp [mem, rejectOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.dst,
    status, show 224 ≠ out by omega]

end CVPRelease.Export
