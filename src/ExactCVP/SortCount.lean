import ExactCVP.SortZero
import ExactCVP.SortRanks
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-- One forward count. The only non-temporary write increments the cell
    selected by the key read from the source. -/
theorem sortCount_step {w : Window} {m : Memory} {src dst u i j c old : ℕ}
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+c < w.hi)
    (index : i+(j+1) = u) (bound : old < u)
    (size : m 202 = (u : ℤ)) (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (key : m (src+i) = (c : ℤ)) (cell : m (dst+c) = (old : ℤ))
    (regs : SortRegs m (j+1) 0) :
    Runs w (block sortCountOps) m 8 (temps ∪ {dst+c})
      (fun z => SortRegs z j 0 ∧ z (dst+c) = ((old+1 : ℕ) : ℤ)) := by
  obtain ⟨cnt, unit, zero⟩ := regs
  have idx : (u : ℤ) - (j+1 : ℤ) = (i : ℤ) := by omega
  have pa : ((src : ℤ) + i).toNat = src+i := by omega
  have pb : ((dst : ℤ) + c).toNat = dst+c := by omega
  have na (a : ℕ) (ha : a ≤ 256) : src+i ≠ a := by omega
  have nb (a : ℕ) (ha : a ≤ 256) : dst+c ≠ a := by omega
  have nr (a : ℕ) (ha : a ≤ 256) : a ≠ dst+c := by omega
  apply Runs.block
  · simp [sortCountOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cnt, unit, size, sp, dp, idx,
      pa, pb, na, nb, key, cell]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [sortCountOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, cnt, size, sp, dp, idx, pa, pb, na, key]
  · simp [SortRegs, sortCountOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, cnt, unit, zero, size, sp, dp, idx, pa, pb, na, nb, nr, key, cell]

/-- Count a table of arbitrary precomputed natural keys in a cleared row. -/
theorem sortCount_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f) (zeros : SortZeros m dst C)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C ≤ w.hi) :
    Runs w sortCountCode m (3 + (u*11+3)) (temps ∪ rg dst C)
      (fun z => Hist z dst C f) := by
  let I (j : ℕ) (z : Memory) := ∀ c < C, z (dst+c) = (sortSeen f (u-j) c : ℤ)
  have init : I u m := by
    intro c hc
    simp [zeros c hc, sortSeen_zero]
  have keep : ∀ j {s z}, SameOutside temps s z → I j s → I j z := by
    intro j s z fr h c hc
    exact (sortHeap fr (by omega)).trans (h c hc)
  have run := sortLoop_run (w := w) (r := r[202]) (ops := sortCountOps) (t := 8)
    (E := temps ∪ rg dst C) (by omega) (by decide) (by omega) size
    Finset.subset_union_left (fun _ => 0) rfl I init keep (by
      intro j s hj fr regs ih
      let i : Fin u := ⟨u-(j+1), by omega⟩
      have idx : i.val+(j+1) = u := by dsimp [i]; omega
      have succ : u-j = i.val+1 := by omega
      have hc := range i
      have size' := (sortKeepReg (a := 202) fr (by omega) (by decide) (by decide)).trans size
      have sp' := (sortKeepReg (a := 220) fr (by omega) (by decide) (by decide)).trans sp
      have dp' := (sortKeepReg (a := 221) fr (by omega) (by decide) (by decide)).trans dp
      have key := sortKeepKeys fr high sep keys i
      have old := (sortSeen_le f i.val (f i)).trans_lt i.isLt
      have tick := sortCount_step (w := w) high sep (by omega) idx old size' sp' dp'
        key (ih (f i) hc) regs
      apply tick.mono (sortSingle (by omega) (by omega)) le_rfl
      rintro z frame ⟨reg, done⟩
      refine ⟨reg, ?_⟩
      intro c cl
      rw [succ, sortSeen_succ f i]
      by_cases eq : f i = c
      · subst c
        simpa using done
      · rw [ite_eq_right eq, Nat.add_zero]
        exact (sortOther frame (by omega) (by omega)).trans (ih c cl))
  apply run.result
  intro z _ h c hc
  simpa only [Nat.sub_zero, sortSeen_all] using h c hc

/-- No entry invariant is imposed on the destination. -/
theorem sortHist_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C ≤ w.hi) :
    Runs w sortHistCode m (3 + (C*6+3) + (3 + (u*11+3))) (temps ∪ rg dst C)
      (fun z => Hist z dst C f) := by
  apply (sortZero_run buckets dp (by omega) top).seq_same
  intro s fr zeros
  exact sortCount_run range
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans size)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans sp)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans dp)
    (sortKeepKeys fr high sep keys) zeros high sep top

end Pilot.B
