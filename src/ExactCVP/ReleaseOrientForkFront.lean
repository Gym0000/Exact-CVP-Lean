import ExactCVP.ReleaseOrientForkLayout

/-! # A common operand envelope and the actual orientation decision -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

open LinftySVP.Algorithm.Structured.Named.Op (lower)
variable {r : Request m n} {s y : Memory} {W : Window} {k : ℕ}

namespace Request

variable (r : Request m n)

def width (k : ℕ) := SparsePairs.width r.B r.t (k+1) r.u r.v

/-- The upper address bound is budgeted by the orientation cutoff.
It is independent of the product of the incoming lengths. -/
def window (k : ℕ) : Window :=
  ⟨258, r.ceiling, n + r.c.q.size + r.c.h.size + r.u.size + r.v.size + 10 +
    (ScoreRAM.scoreWidth (r.width k) m n + 1), by decide⟩

theorem score_room (k : ℕ) :
    ScoreRAM.scoreWidth (r.width k) m n + 1 ≤ ((r.window k).env 0).width :=
  (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

def frontTicks := 6 + OrientTest.exactTicks r.c n r.u r.v

theorem tick_bound : r.frontTicks + 1 ≤ 5*n+24 := by
  have := OrientTest.exponent_le r.c n
  unfold frontTicks OrientTest.exactTicks
  split <;> omega

end Request

structure Room (r : Request m n) (W : Window) : Prop where
  base : r.F ≤ W.hi
  test : BudgetGate.Room W n (OrientTest.dataWidth r.c r.u r.v)
  h : r.c.h.size ≤ W.width

theorem Layout.room (a : Layout r) (k : ℕ) : Room r (r.window k) := by
  have := a.high
  constructor
  · simp only [Request.window, Request.ceiling]; omega
  · constructor
    · simp only [Request.window, Request.ceiling]; omega
    · simp only [Request.window, OrientTest.dataWidth]; omega
  · simp only [Request.window]; omega

theorem test_exact (a : Raw r s) (room : Room r W) :
    ∃ y, ExactRun W (block testOps) s y 6 low ∧ OrientTest.AtInput r.c n r.u r.v y := by
  have hi := room.test.bank
  have wn : bits (s 121) ≤ (W.env 0).width := a.regs.cols ▸ room.test.rank
  have wq : bits (s 122) ≤ (W.env 0).width :=
    a.regs.q ▸ room.test.data (OrientTest.width_q ..)
  have wh : bits (s 123) ≤ (W.env 0).width := by
    rw [a.regs.h]
    exact data_word room.h
  have wu : bits (s 124) ≤ (W.env 0).width :=
    a.regs.u ▸ room.test.data (OrientTest.width_left ..)
  have wv : bits (s 125) ≤ (W.env 0).width :=
    a.regs.v ▸ room.test.data (OrientTest.width_right ..)
  have safe : safeBlock W testOps s := by
    simp [testOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, wn, wq, wh, wu, wv]
    omega
  have written : writesIn low testOps s := by
    simp [testOps, writesIn, lower, Op.writeAddress, mem_low]
  refine ⟨_, ExactRun.ofBlock testOps safe written, a.pos, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [testOps, evalBlock, lower, Op.eval, Finsupp.update_apply, a.regs.cols,
      a.regs.h, a.regs.q, a.regs.u, a.regs.v]

/-- In addition to the raw entry, keep the actual postcondition of the
22-instruction orientation text, including the previous test input memory. -/
structure Tested (r : Request m n) (s y : Memory) : Prop where
  raw : Raw r y
  frame : SameOutside low s y
  physical : ∃ a, OrientTest.AtInput r.c n r.u r.v a ∧
    OrientTest.Output r.c n r.u r.v a y

theorem Tested.on (d : Tested r s y) : 0 < y 210 ↔ r.Small := by
  obtain ⟨_, _, out⟩ := d.physical
  exact out.positive.trans r.scaled.symm

theorem Tested.decision (d : Tested r s y) :
    y 210 = ((decide (r.count ≤ r.cutoff)).toNat : ℤ) ∧
    y 211 = (r.cutoff : ℤ) ∧ y 212 = (Meter.limit r.c n : ℤ) ∧
    y 27 = (r.count : ℤ) - r.cutoff := by
  obtain ⟨_, _, out⟩ := d.physical
  exact ⟨out.bit, out.power, out.limit, out.excess⟩

theorem Tested.word (d : Tested r s y) (W : Window) : bits (y 210) ≤ (W.env 0).width := by
  obtain ⟨_, _, out⟩ := d.physical
  have h : bits (y 210) ≤ 1 := by rcases out.zero_one with e | e <;> rw [e] <;> decide
  exact h.trans (by simp [Window.env])

theorem Tested.handoff (d : Tested r s y) {M : Type → Type} [Monad M]
    (coins : ∀ l, M (Fin l → Bool)) (draw : DenseCoeff.Interpreter n M) :
    Orient.program r.c r.B r.t r.w r.xs r.ys coins draw =
      (if 0 < y 210 then pure r.choice else do
        let a ← DenseCoeff.runWith r.c r.B r.t r.t 0 (ActualTags.bitLift r.w) r.xs r.ys coins draw
        let b ← DenseCoeff.runWith r.c r.B r.t 0 r.t (ActualTags.bitLift r.w) r.ys r.xs coins draw
        pure (Orient.combine r.B r.t a b)) := by
  obtain ⟨_, _, out⟩ := d.physical
  exact out.handoff r.B r.t r.w coins draw

theorem front_exact (a : Raw r s) (room : Room r W) :
    ∃ y, ExactRun W front s y r.frontTicks low ∧ Tested r s y := by
  obtain ⟨x, setup, i⟩ := test_exact a room
  obtain ⟨y, steps, out, frame, pre⟩ := OrientTest.program_exact room.test i
  have gate : ExactRun W OrientTest.program x y (OrientTest.exactTicks r.c n r.u r.v)
      OrientTest.writeCells := ⟨steps, frame, pre⟩
  have sub : OrientTest.writeCells ⊆ low := by
    intro j hj
    simp only [OrientTest.writeCells, Finset.mem_union, mem_rg, Finset.mem_insert,
      Finset.mem_singleton] at hj
    rw [mem_low]
    omega
  have path := setup.seq (gate.enlarge sub)
  exact ⟨y, path, a.keep (keep_low path.frame _), path.frame, x, i, out⟩

theorem front_runs (a : Raw r s) (k : ℕ) :
    Runs (r.window k) front s r.frontTicks low (Tested r s) ∧
    PrefixIn front s r.frontTicks low := by
  obtain ⟨_, path, out⟩ := front_exact a (a.layout.room k)
  exact ⟨path.runs out, path.writes⟩

#print axioms test_exact
#print axioms Tested.handoff
#print axioms front_runs

end CVPRelease.OrientFork

