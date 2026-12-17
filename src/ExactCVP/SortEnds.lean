import ExactCVP.SortLoop
import ExactCVP.SortRanks
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-- At the end of the prefix pass, each cursor is just past its bucket. -/
def SortEnds {u : ℕ} (m : Memory) (dst C : ℕ) (f : Fin u → ℕ) : Prop :=
  ∀ c < C, m (dst+C+c) = (sortStart f (c+1) : ℤ)

theorem sortKeepHist {u dst C n : ℕ} {f : Fin u → ℕ} {m z : Memory}
    (fr : SameOutside (temps ∪ rg (dst+C) n) m z) (high : 257 < dst)
    (hist : Hist m dst C f) : Hist z dst C f := by
  intro c hc
  refine (fr _ ?_).trans (hist c hc)
  simp only [Finset.mem_union, mem_temps, mem_rg]
  omega

theorem sortEnds_step {w : Window} {m : Memory} {dst C i j acc n : ℕ}
    (high : 257 < dst) (top : dst+C+C ≤ w.hi)
    (index : i+(j+1) = C) (bound : acc+n ≤ w.hi)
    (buckets : m 204 = (C : ℤ)) (ptr : m 221 = (dst : ℤ))
    (cell : m (dst+i) = (n : ℤ)) (regs : SortRegs m (j+1) acc) :
    Runs w (block sortEndsOps) m 7 (temps ∪ {dst+C+i})
      (fun z => SortRegs z j (acc+n) ∧ z (dst+C+i) = ((acc+n : ℕ) : ℤ)) := by
  obtain ⟨cnt, unit, sum⟩ := regs
  have idx : (C : ℤ) - (j+1 : ℤ) = (i : ℤ) := by omega
  have pa : ((dst : ℤ) + i).toNat = dst+i := by omega
  have pb : ((dst : ℤ) + i + C).toNat = dst+C+i := by omega
  have na (a : ℕ) (ha : a ≤ 256) : dst+i ≠ a := by omega
  have nr (a : ℕ) (ha : a ≤ 256) : a ≠ dst+C+i := by omega
  apply Runs.block
  · simp [sortEndsOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cnt, unit, sum, buckets, ptr,
      idx, pa, pb, na, cell]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [sortEndsOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, cnt, buckets, ptr, idx, pb]
  · simp [SortRegs, sortEndsOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, cnt, unit, sum, buckets, ptr, idx, pa, pb, na, nr, cell]

/-- Running sums read the histogram and write only the cursor row. -/
theorem sortEnds_run {w : Window} {m : Memory} {dst u C : ℕ} {f : Fin u → ℕ}
    (buckets : m 204 = (C : ℤ)) (ptr : m 221 = (dst : ℤ))
    (hist : Hist m dst C f)
    (high : 257 < dst) (top : dst+C+C ≤ w.hi) (cap : u ≤ w.hi) :
    Runs w sortEndsCode m (3 + (C*10+3)) (temps ∪ rg (dst+C) C)
      (fun z => Hist z dst C f ∧ SortEnds z dst C f) := by
  let I (j : ℕ) (z : Memory) := ∀ c < C-j, z (dst+C+c) = (sortStart f (c+1) : ℤ)
  have keep : ∀ j {s z}, SameOutside temps s z → I j s → I j z := by
    intro j s z fr h c hc
    exact (sortHeap fr (by omega)).trans (h c hc)
  have run := sortLoop_run (w := w) (r := r[204]) (ops := sortEndsOps) (t := 7)
    (E := temps ∪ rg (dst+C) C) (by omega) (by decide) (by omega) buckets
    Finset.subset_union_left (fun j => sortStart f (C-j)) (by simp [sortStart_zero])
    I (fun c hc => False.elim (by omega)) keep (by
      intro j s hj fr regs ih
      let i := C-(j+1)
      have idx : i+(j+1) = C := by dsimp [i]; omega
      have succ : C-j = i+1 := by omega
      have bound := (sortStart_le f (i+1)).trans cap
      rw [sortStart_succ] at bound
      have buckets' := (sortKeepReg (a := 204) fr (by omega) (by decide) (by decide)).trans buckets
      have ptr' := (sortKeepReg (a := 221) fr (by omega) (by decide) (by decide)).trans ptr
      have cell := sortKeepHist fr high hist i (by omega)
      have tick := sortEnds_step high top idx bound buckets' ptr' cell regs
      apply tick.mono (sortSingle (by omega) (by omega)) le_rfl
      rintro z frame ⟨reg, done⟩
      refine ⟨by rw [succ, sortStart_succ]; exact reg, ?_⟩
      intro c hc
      by_cases eq : c = i
      · subst c
        rw [sortStart_succ]
        exact done
      · exact (sortOther frame (by omega) (by omega)).trans (ih c (by omega)))
  apply run.result
  intro z fr h
  exact ⟨sortKeepHist fr high hist, fun c hc => h c (by omega)⟩

end Pilot.B
