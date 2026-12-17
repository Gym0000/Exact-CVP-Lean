import ExactCVP.ReleaseOrderFrameAccess

/-!
# Boundary fixture with destructive order exits

For tests only, an eleven-instruction block clobbers the cached base,
quota, frontier and a signed input, consumes one word and reports either
a miss or a one-dimensional negative coefficient at the last used address.
-/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (eval writeAddress instruction)
open Spec (Coeff)

namespace Boundary

def neg : Coeff 1 := fun _ => -7

def answer (hit : Bool) : Option (Coeff 1) := if hit then some neg else none

def tag (hit : Bool) : ℤ := if hit then 1 else 0

def address (hit : Bool) (p : ℕ) : ℤ := if hit then p else 0

def testOps (p : ℕ) (hit : Bool) : Ops :=
  [.const ⟨120, by decide⟩ (-91), .const ⟨129, by decide⟩ (-92),
   .const ⟨212, by decide⟩ (-93), .const baseReg (-94),
   .const ⟨173, by decide⟩ (p+1 : ℕ), .const ⟨183, by decide⟩ (tag hit),
   .const ⟨184, by decide⟩ (address hit p), .const ⟨185, by decide⟩ 0,
   .const ⟨20, by decide⟩ p, .const ⟨21, by decide⟩ (-7),
   .store ⟨20, by decide⟩ ⟨21, by decide⟩]

def testCode (p : ℕ) (hit : Bool) := image (testOps p hit)

def testWrites (p : ℕ) : Finset ℕ := {120,129,212,222,173,183,184,185,20,21,p}

def testWindow := Spill.window 258 26 9

def code (x y : Bool) : Program :=
  startCode ++ (testCode 282 x ++ (betweenCode ++ (testCode 283 y ++ finishCode)))

theorem lengths (x y : Bool) :
    (testCode 282 x).length = 11 ∧ (testCode 283 y).length = 11 ∧ (code x y).length = 164 :=
  ⟨rfl, rfl, rfl⟩

variable {s t : State} {H : Program} {p : ℕ} {m : Memory} {hit x y : Bool}

theorem test_checked (lo : 282 ≤ p) (hi : p ≤ 283) (hit : Bool) (m : Memory) :
    Spill.Checked testWindow (testOps p hit) m (evalBlock (testOps p hit) m) (testWrites p) := by
  constructor
  · simp [testOps, safeBlock, safeOp, lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, baseReg]
    interval_cases p <;> cases hit <;> decide
  · simp [testOps, testWrites, writesIn, lower, writeAddress, eval, baseReg, Finsupp.update_apply]
  · rfl

structure Clobbered (p : ℕ) (hit : Bool) (m : Memory) : Prop where
  first : m 120 = -91
  brk : m 129 = -92
  quota : m 212 = -93
  base : m 222 = -94
  frontier : m 173 = ((p+1 : ℕ) : ℤ)
  flag : m 183 = tag hit
  pointer : m 184 = address hit p
  key : m 185 = 0
  last : m p = -7

theorem clobbered (lo : 282 ≤ p) (hit : Bool) (m : Memory) :
    Clobbered p hit (evalBlock (testOps p hit) m) := by
  have ne (j : ℕ) (hj : j < 256) : j ≠ p := by omega
  constructor <;>
    simp [testOps, baseReg, evalBlock, eval, lower, Finsupp.update_apply,
      ne 120 (by decide), ne 129 (by decide), ne 212 (by decide), ne 222 (by decide),
      ne 173 (by decide), ne 183 (by decide), ne 184 (by decide), ne 185 (by decide)]

theorem Clobbered.row (h : Clobbered p hit m) (lo : 282 ≤ p) :
    GroupEngine.OutputRow 1 3 (p+1) m (answer hit) ∧ Separate 265 m (answer hit) := by
  cases hit with
  | false => exact ⟨⟨h.flag, h.pointer, h.key⟩, fun _ e => nomatch e⟩
  | true =>
    have ptr : m 184 = (p : ℤ) := h.pointer
    refine ⟨⟨h.flag, p, ptr, by omega, le_rfl, ?_, ?_⟩, ?_⟩
    · intro i
      have e : i.val = 0 := by omega
      rw [e, Nat.add_zero]
      exact h.last
    · intro i
      exact (by decide : bits (-7) ≤ 3)
    · intro z _
      rw [ptr, Int.toNat_natCast]
      omega

theorem test_placed (lo : 282 ≤ p) (hi : p ≤ 283) (clean : Guest.Clean p s.mem)
    (live : s.halted = false) (site : Guest.Placed H s.pc (testCode p hit)) :
    ∃ t, run H 11 s = PMF.pure t ∧ t.pc = s.pc+11 ∧ t.halted = false ∧
      Clobbered p hit t.mem ∧ Completed p (p+1) 3 s.mem t.mem (answer hit) ∧
      Separate 265 t.mem (answer hit) := by
  have loc : At H s.pc (fragment ctl (lowered (block (testOps p hit))) s.pc) := by
    rw [fixed]
    exact site
  have e := (test_checked lo hi hit s.mem).exactRun
  obtain ⟨t, eq, pc, alive, span⟩ := e.steps s rfl
  have actual := (span H live loc _ le_rfl).run
  have res : Clobbered p hit t.mem := eq.symm ▸ clobbered lo hit s.mem
  have fr : SameOutside (testWrites p) s.mem t.mem := eq.symm ▸ e.frame
  have keep (i : ℕ) (high : 257 ≤ i) (ne : i ≠ p) : t.mem i = s.mem i := by
    apply fr
    simp only [testWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨t, actual, pc, alive live, res, ⟨keep _ le_rfl (by omega),
    fun i h l => keep i (by omega) l.ne, res.frontier, Nat.le_succ _,
    fun i h => (keep i (by omega) (by omega)).trans (clean i (by omega)),
    (res.row lo).1⟩, (res.row lo).2⟩

#print axioms testCode
#print axioms code
#print axioms lengths
#print axioms test_checked
#print axioms clobbered
#print axioms Clobbered.row
#print axioms test_placed

end Boundary

end CVPRelease.OrderFrame
