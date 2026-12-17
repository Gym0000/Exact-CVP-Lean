import ExactCVP.ReleaseBurstSpec

/-! Setup and loop test. All remaining counts are nonnegative, and
integer division is applied only to a number and itself. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

theorem init_checked (room : 256 < w.hi) (args : Args p m i right B q a) :
    Checked w (block init) a [.other,.other] startup
      (fun v => Args p m i right B q v ∧ v 20 = 0 ∧ v 22 = 1) := by
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Checked.block
  · simp [LocalOps, init, Named.Op.lower, Op.instruction, Accounts, readCells, LocalReg]
  · simp [init, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands,
      one, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [init, writesIn, Named.Op.lower, Op.writeAddress, mem_startup]
  · refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      simp [init, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.base, args.rows,
        args.incoming, args.side, args.quota, args.ptr]
  · rfl

theorem test_checked (room : 256 < w.hi) (hm : m ≤ w.hi) (hB : B ≤ w.hi) (hk : k ≤ m)
    (args : Args p m i right B q a) (count : a 20 = (k : ℤ)) (unit : a 22 = 1) :
    Checked w (block testOps) a [.other,.other,.other] {21} (Ready p m i right B q k) := by
  have wm : addressBits m ≤ (w.env 0).width := address_word hm
  have wk : addressBits k ≤ (w.env 0).width := address_word (hk.trans hm)
  have wb : addressBits B ≤ (w.env 0).width := address_word hB
  have wd : bits ((m : ℤ) - k) ≤ (w.env 0).width := by
    rw [← Int.natCast_sub hk]
    exact address_word ((Nat.sub_le ..).trans hm)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have flag : bits (((m : ℤ) - k) / ((m : ℤ) - k)) ≤ (w.env 0).width := by
    rw [Slots.gap_bit]
    split
    · exact Nat.zero_le _
    · exact w1
  apply Checked.block
  · simp [LocalOps, testOps, Named.Op.lower, Op.instruction, Accounts, readCells, LocalReg]
  · simp [testOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, args.rows, args.quota, count, wm, wk, wd, flag, wb]
    omega
  · simp [testOps, writesIn, Named.Op.lower, Op.writeAddress]
  · refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩ <;>
      simp [testOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.base, args.rows,
        args.incoming, args.side, args.quota, args.ptr, count, unit, gate, Slots.gap_bit]
  · rfl

theorem setup_checked (room : 256 < w.hi) (hm : m ≤ w.hi) (hB : B ≤ w.hi)
    (args : Args p m i right B q a) :
    Checked w setup a [.other,.other,.other,.other,.other] startup
      (Ready p m i right B q 0) := by
  refine (init_checked room args).seq [.other,.other,.other] (Finset.Subset.refl _) ?_
  rintro v _ ⟨args',count,unit⟩
  exact (test_checked room hm hB (Nat.zero_le _) args' count unit).mono
    (by simp [mem_startup]) (fun _ _ r => r)

theorem advance_checked (room : 256 < w.hi) (hk : k < w.hi) (hB : B+1 ≤ w.hi)
    (args : Args p m i right (B+1) q a) (count : a 20 = (k : ℤ)) (unit : a 22 = 1) :
    Checked w (block advance) a [.other,.other] {20,204}
      (fun v => Args p m i right B q v ∧ v 20 = ((k+1 : ℕ) : ℤ) ∧ v 22 = 1) := by
  have wk : addressBits k ≤ (w.env 0).width := address_word hk.le
  have wb : bits ((B : ℤ)+1) ≤ (w.env 0).width := by simpa using address_word hB
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Checked.block
  · simp [LocalOps, advance, Named.Op.lower, Op.instruction, Accounts, readCells, LocalReg]
  · simp [advance, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, args.quota, count, unit, wb, wk, w1]
    omega
  · simp [advance, writesIn, Named.Op.lower, Op.writeAddress]
  · refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      simp [advance, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.base, args.rows,
        args.incoming, args.side, args.quota, args.ptr, count, unit]
  · rfl

theorem refresh_checked (room : 256 < w.hi) (hm : m ≤ w.hi) (hB : B+1 ≤ w.hi) (hk : k < m)
    (args : Args p m i right (B+1) q a) (count : a 20 = (k : ℤ)) (unit : a 22 = 1) :
    Checked w (.seq (block advance) (block testOps)) a [.other,.other,.other,.other,.other]
      {20,21,204} (Ready p m i right B q (k+1)) := by
  refine (advance_checked room (hk.trans_le hm) hB args count unit).seq
    [.other,.other,.other] (by simp) ?_
  rintro v _ ⟨args',count',unit'⟩
  exact (test_checked room hm (by omega) hk args' count' unit').mono
    (by simp) (fun _ _ r => r)

end CVPRelease.Burst

