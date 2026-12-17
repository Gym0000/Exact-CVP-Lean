import ExactCVP.ReleaseRectKeepResult

/-! # Exact clock accounting for the two transfers and eleven connecting instructions -/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → writeAddr

open LinftySVP.Algorithm (instructionCost)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}
variable {F : ℕ}

/-- The same sum is paid twice. It depends on the original signed words,
including zeros, and on each individual effective address. -/
noncomputable def transferCost (F : ℕ) (m : Memory) :=
  ∑ i : Fin regs.length, Spill.slotCost ptr regs[i.val] F i.val (m regs[i.val].val)

theorem transfer_le (hi : 265 ≤ F) (m : Memory) :
    transferCost F m ≤ 66 * (56 + 2*F.size + width m) := by
  have wide := Spill.fits_width .save 0 regs m
  calc
    _ ≤ ∑ _i : Fin regs.length, (56 + 2*F.size + width m) := by
      apply Finset.sum_le_sum
      intro i _
      exact Spill.slotCost_le _ _ (by omega : 258 ≤ F) (i.isLt.trans_le valid.length_le)
        (wide i.val i.isLt)
    _ = _ := by simp [count]

theorem advance_cost (base : m 126 = (F : ℤ)) :
    Clear.blockCharge advance m = 40 + F.size := by
  simp [advance, Clear.blockCharge, Named.Op.lower, instr, evalOp, instructionCost,
    FasterSVP.RAM.Instr.cost, Finsupp.update_apply, base]
  change 13 + (20 + F.size + 7 + 0) = _
  omega

theorem enter_cost (r : Raw p C D R h m) :
    Clear.blockCharge enterOps m = transferCost p.free m + (40+p.free.size) := by
  have hi : 258 ≤ p.free := (show 258 ≤ 265 by decide).trans r.space.high
  have loc : m ptr.val = (p.free : ℤ) := r.ports.free
  obtain ⟨u, step, _⟩ := Spill.checked (W := window p.free c (width m)) valid hi loc
    (by rw [count]; exact le_max_left ..) (Spill.fits_width .save p.free regs m)
  have kept : u 126 = (p.free : ℤ) := (step.frame _ (valid.pointer hi)).trans loc
  rw [enterOps, Verdict.charge_append, step.out, advance_cost kept,
    Spill.charge_from valid hi loc]
  simp only [transferCost, Nat.zero_add, Spill.src]

/-- The nine instructions preceding the loads do not touch any spill cell. -/
theorem prep_effect (hi : 265 ≤ F) (header : u 264 = ((F+66 : ℕ) : ℤ))
    (saved : Saved F m u) :
    let v := evalBlock (recover ++ report) u
    v ptr.val = (F : ℤ) ∧ Saved F m v := by
  constructor
  · simp [recover, report, ptr, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, header]
  · intro i lt
    have wr : writesIn ({20,126} ∪ rg 210 5) (recover ++ report) u := by
      simp [recover, report, writesIn, Named.Op.lower, writeAddr, mem_rg]
    refine (evalBlock_frame wr _ ?_).trans (saved i lt)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega

def reportBits (u : Memory) := bits (u 141) + bits (u 142) + bits (u 143) + bits (u 144)

theorem prep_cost (header : u 264 = ((F+66 : ℕ) : ℤ)) :
    Clear.blockCharge (recover ++ report) u = 173 + 2*(F+66).size + reportBits u := by
  simp [recover, report, Clear.blockCharge, Named.Op.lower, instr, evalOp,
    instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply, header]
  change 15 + (23 + bits ((F : ℤ)+66) + (13 + (21 + bits ((F : ℤ)+66) + 7 +
    (6 + (22 + bits (u 141) + (22 + bits (u 142) + (22 + bits (u 143) +
      (22 + bits (u 144) + 0)))))))) = _
  have addr : bits ((F : ℤ)+66) = (F+66).size := by
    simpa using (show bits ((F+66 : ℕ) : ℤ) = (F+66).size from rfl)
  unfold reportBits
  omega

theorem reload_cost (hi : 265 ≤ F) (base : u ptr.val = (F : ℤ)) (cells : Saved F m u) :
    Clear.blockCharge (Spill.ops .restore ptr 0 regs) u = transferCost F m := by
  rw [Spill.charge_from valid (by omega : 258 ≤ F) base, transferCost]
  apply Finset.sum_congr rfl
  intro i _
  have lt : i.val < 66 := i.isLt.trans_eq count
  simp only [Nat.zero_add, Nat.add_zero, Spill.src, cells i.val lt, index]

theorem leave_cost (hi : 265 ≤ F) (header : u 264 = ((F+66 : ℕ) : ℤ))
    (saved : Saved F m u) :
    Clear.blockCharge leaveOps u =
      173 + 2*(F+66).size + reportBits u + transferCost F m := by
  obtain ⟨base, cells⟩ := prep_effect hi header saved
  rw [leaveOps, ← List.append_assoc, Verdict.charge_append, prep_cost header,
    reload_cost hi base cells]

#print axioms transfer_le
#print axioms enter_cost
#print axioms leave_cost

end CVPRelease.RectKeep

