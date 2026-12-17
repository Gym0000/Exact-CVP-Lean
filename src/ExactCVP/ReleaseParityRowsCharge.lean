import ExactCVP.ReleaseParityRowsPlaced

/-!
# Exact logarithmic-time charges

The cap in `bitCost` prices every instruction at the window's unit price.
Here we also compute the actual charge, which depends on the placement,
both bases, dimensions and the signed words read. Register-address prices
are constants. The jump prices include the bit length of each target.
-/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open LinftySVP.Algorithm (instructionCost run_add)
open LinftySVP.Algorithm.Structured.Op (instruction eval)

variable {P : Program} {t v : State} {s : Memory} {b xp i u n : ℕ}

/-- One multiplication and two constant writes. -/
def setupCharge (u n : ℕ) := 35 + (u.size+1)*(n.size+1)

/-- Test of the countdown at the head of the loop. -/
def testCharge (pc count : ℕ) := 6 + (pc+3).size + count.size

/-- Constant write to control 256 followed by its unconditional jump. -/
def transferCharge (target : ℕ) := 22 + target.size

/-- The seven addends correspond to the seven body instructions in order. -/
def cellCharge (b xp i : ℕ) (x : ℤ) :=
  (17 + (i+1).size) +
  (18 + b.size + i.size) +
  (11 + (b+i).size + x.natAbs.size) +
  (16 + (x.natAbs.size+1)*3) +
  (17 + (x%2).natAbs.size) +
  (19 + xp.size + i.size) +
  (11 + (xp+i).size + (x%2+1).natAbs.size)

/-- The exit target is twelve instructions past the guard. -/
def loopCharge (pc b xp : ℕ) (s : Memory) : ℕ → ℕ
  | 0 => testCharge pc 0 + transferCharge (pc+12)
  | i+1 => testCharge pc (i+1) + cellCharge b xp i (s (b+i)) +
      transferCharge pc + loopCharge pc b xp s i

def charge (pc b xp u n : ℕ) (s : Memory) :=
  setupCharge u n + loopCharge (pc+3) b xp s (u*n)

/-- Specification-side sum of the machine's actual instruction prices. -/
noncomputable def blockCharge : Ops → Memory → ℕ
  | [], _ => 0
  | o :: os, s =>
    let op := o.lower bank 0
    instructionCost s op.instruction + blockCharge os (op.eval s false)

theorem same_return {a b : State} (eq : PMF.pure a = PMF.pure b) : a = b := by
  have h : a ∈ (PMF.pure a).support := by simp
  rw [eq] at h
  exact (PMF.mem_support_pure_iff _ _).mp h

theorem block_charge (os : Ops) (det : ∀ o ∈ os, ∀ d, o.lower bank 0 ≠ .fairBit d)
    (live : t.halted = false) (code : At P t.pc (fragment ctl (lowered (block os)) t.pc))
    (path : run P os.length t = PMF.pure v) :
    v.time = t.time + blockCharge os t.mem := by
  induction os generalizing t with
  | nil =>
    have eq : t = v := same_return path
    rw [eq, blockCharge, Nat.add_zero]
  | cons o os ih =>
    let c := LinftySVP.Algorithm.Structured.Deterministic.atom ctl (o.lower bank 0)
      (det o List.mem_cons_self)
    have first : run P 1 t = PMF.pure (c.result t) := c.correct P t live code.first
    rw [List.length_cons, Nat.add_comm, run_add, first, PMF.pure_bind] at path
    have later := ih (fun x hx => det x (List.mem_cons_of_mem _ hx))
      (c.result_running t live) code.second path
    rw [later, blockCharge, ← Nat.add_assoc]
    rfl

theorem setup_price (ru : s 100 = (u : ℤ)) (rn : s 101 = (n : ℤ)) :
    blockCharge initOps s = setupCharge u n := by
  simp [initOps, blockCharge, Named.Op.lower, instruction, instructionCost,
    FasterSVP.RAM.Instr.cost, ru, rn]
  change 20 + (u.size+1)*(n.size+1) + (7+8) = 35 + (u.size+1)*(n.size+1)
  omega

theorem cell_price {x : ℤ} (src : 256 < b+i)
    (rb : s 103 = (b : ℤ)) (rx : s 208 = (xp : ℤ)) (cur : Cursor (i+1) s)
    (word : s (b+i) = x) : blockCharge cellOps s = cellCharge b xp i x := by
  have nb : b+i ≠ 20 := by omega
  have ns : b+i ≠ 23 := by omega
  simp [cellOps, blockCharge, Named.Op.lower, instruction, instructionCost,
    FasterSVP.RAM.Instr.cost, eval, Finsupp.update_apply, cur.left, cur.one, cur.two,
    rb, rx, B.HashRAM.indexNat, nb, ns, word]
  rw [← Int.natCast_succ, ← Nat.cast_add, ← Nat.cast_add]
  change 16 + (i+1).size + 1 +
    (18 + b.size + i.size +
    (11 + (b+i).size + x.natAbs.size +
    (16 + (x.natAbs.size+1)*3 +
    (16 + (x%2).natAbs.size + 1 +
    (19 + xp.size + i.size +
    (11 + (xp+i).size + (x%2+1).natAbs.size)))))) = _
  unfold cellCharge
  omega

theorem test_price (cnt : t.mem 20 = (i : ℤ)) :
    (testState 20 (t.pc+3) t).time = t.time + testCharge t.pc i := by
  change t.time + (6 + (t.pc+3).size + bits (t.mem 20)) = _
  rw [cnt]
  rfl

theorem transfer_price (target : ℕ) (t : State) :
    (LinftySVP.Algorithm.Structured.transfer ctl target t).time =
      t.time + transferCharge target := by
  change t.time + 11 + (10 + target.size + bits ((t.mem.update ctl 1) ctl)) = _
  simp only [Finsupp.update_apply, ite_true]
  change t.time + 11 + (10 + target.size + 1) = t.time + (22 + target.size)
  omega

#print axioms charge
#print axioms block_charge
#print axioms setup_price
#print axioms cell_price
#print axioms test_price
#print axioms transfer_price

end CVPRelease.ParityRows
