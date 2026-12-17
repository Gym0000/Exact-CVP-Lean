import ExactCVP.SortLoop
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

def SortZeros (m : Memory) (dst C : ℕ) : Prop :=
  ∀ c < C, m (dst+c) = 0

theorem sortZero_step {w : Window} {m : Memory} {dst j : ℕ}
    (high : 257 < dst) (top : dst+j < w.hi)
    (ptr : m 221 = (dst : ℤ)) (regs : SortRegs m (j+1) 0) :
    Runs w (block sortZeroOps) m 3 (temps ∪ {dst+j})
      (fun z => SortRegs z j 0 ∧ z (dst+j) = 0) := by
  obtain ⟨cnt, unit, zero⟩ := regs
  have addr : ((dst : ℤ) + j).toNat = dst+j := by omega
  have ne (a : ℕ) (ha : a ≤ 256) : a ≠ dst+j := by omega
  apply Runs.block
  · simp [sortZeroOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cnt, unit, zero, ptr, addr]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [sortZeroOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, cnt, unit, ptr, addr]
  · simp [SortRegs, sortZeroOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, cnt, unit, zero, ptr, addr, ne]

/-- Clear each histogram cell without reading its original value. -/
theorem sortZero_run {w : Window} {m : Memory} {dst C : ℕ}
    (size : m 204 = (C : ℤ)) (ptr : m 221 = (dst : ℤ))
    (high : 257 < dst) (top : dst+C ≤ w.hi) :
    Runs w sortZeroCode m (3 + (C*6+3)) (temps ∪ rg dst C)
      (fun z => SortZeros z dst C) := by
  let I (j : ℕ) (z : Memory) := ∀ c, j ≤ c → c < C → z (dst+c) = 0
  have keep : ∀ j {s z}, SameOutside temps s z → I j s → I j z := by
    intro j s z fr h c hj hc
    exact (sortHeap fr (by omega)).trans (h c hj hc)
  have run := sortLoop_run (w := w) (r := r[204]) (ops := sortZeroOps) (t := 3)
    (E := temps ∪ rg dst C) (by omega) (by decide) (by omega) size
    Finset.subset_union_left (fun _ => 0) rfl I
    (fun c h hc => False.elim (by omega)) keep (by
      intro j s hj fr regs ih
      have p := (sortKeepReg (a := 221) fr (by omega) (by decide) (by decide)).trans ptr
      apply (sortZero_step (w := w) high (by omega) p regs).mono
        (sortSingle (by omega) (by omega)) le_rfl
      rintro z frame ⟨reg, done⟩
      refine ⟨reg, ?_⟩
      intro c hjc hc
      by_cases eq : c = j
      · subst c
        exact done
      · exact (sortOther frame (by omega) (by omega)).trans (ih c (by omega) hc))
  exact run.result (fun _ _ h c hc => h c (Nat.zero_le _) hc)

end Pilot.B
