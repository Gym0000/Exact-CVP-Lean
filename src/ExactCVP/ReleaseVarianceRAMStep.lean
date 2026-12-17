import ExactCVP.ReleaseVarianceRAMReduce
import ExactCVP.ReleaseVarianceRAMSave
import ExactCVP.ReleaseVarianceRAMMeasure

/-! # One iteration from three indexed reads through the successful back edge -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


variable {k H p j : ℕ} {W : Window} {m u : Memory} {a : Bases} {x : Data k}

def advanceWrites : Finset ℕ := {22, 210, 211}

theorem advance_run (room : 256 < W.hi) (top : k ≤ W.hi) (i : Fin k)
    (hj : i.val + (j+1) = k) (idx : m 211 = (i.val : ℤ))
    (left : m 210 = ((j+1 : ℕ) : ℤ)) :
    Runs W (block advanceOps) m 3 advanceWrites (fun u =>
      u 211 = ((i.val+1 : ℕ) : ℤ) ∧ u 210 = (j : ℤ)) := by
  refine Runs.block advanceOps ?_ ?_ ⟨?_, ?_⟩
  · have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have cnt := address_word (w := W) (show j+1 ≤ W.hi by omega)
    have iv := address_word (w := W) (show i.val ≤ W.hi by omega)
    simp at cnt iv
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, idx, left]
    omega
  · simp [advanceOps, advanceWrites, writesIn, Named.Op.lower, writeAddress]
  all_goals simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, idx, left]

/-- The new maximum has a derived bound even at the first successful test. -/
structure Progress {k : ℕ} (x : Data k) (H done left : ℕ) (m : Memory) : Prop where
  index : m 211 = (done : ℤ)
  counter : m 210 = (left : ℤ)
  peak : m 212 = (x.peak done : ℤ)
  small : x.peak done ≤ rawWidth H

def oneWrites (dst : ℕ) := bankWrites ∪ rg dst 2

theorem one_sub (dst : ℕ) (i : Fin k) :
    oneWrites (dst+2*i.val) ⊆ scanWrites dst k :=
  Finset.union_subset_union (Finset.Subset.refl _) (rg_subset (by omega) (by omega))

theorem tail_run (l : Layout W a k H p) (i : Fin k) (hj : i.val+(j+1) = k)
    (prog : Progress x H i.val (j+1) m) (saved : Saved (a.qs+2*i.val) (x.q i) m)
    (fit : ratBits (x.q i) ≤ rawWidth H) :
    Runs W (.seq measure (block advanceOps)) m (measureTicks (rawWidth H)+3)
      (countWrites ∪ advanceWrites) (fun u => Progress x H (i.val+1) j u ∧
        WordsAt u (a.qs+2*i.val) (qw (x.q i))) := by
  apply (measure_run l.room l.raw prog.peak prog.small saved.num saved.den saved.zero fit).seq
  intro v f mx
  apply (advance_run l.room l.cut i hj ((f 211 (by decide)).trans prog.index)
    ((f 210 (by decide)).trans prog.counter)).result
  rintro z g ⟨idx, left⟩
  refine ⟨⟨idx, left, ?_, ?_⟩, ?_⟩
  · rw [x.peak_step]
    exact (g 212 (by decide)).trans mx
  · rw [x.peak_step]
    exact max_le prog.small fit
  · intro r
    refine ((frame_union_trans f g) _ ?_).trans (saved.pair r)
    have := l.qsHigh
    simp only [countWrites, Setup.loopWrites, advanceWrites, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    omega

theorem one_step (l : Layout W a k H p) (h : Input x a p m) (fit : x.fieldBits ≤ H)
    (i : Fin k) (hj : i.val+(j+1) = k) (prog : Progress x H i.val (j+1) m) :
    Runs W body m (bodyTicks H) (oneWrites (a.qs+2*i.val))
      (fun u => Progress x H (i.val+1) j u ∧ WordsAt u (a.qs+2*i.val) (qw (x.q i))) := by
  let dst := a.qs + 2*i.val
  have path := (reduce_run l h fit i prog.index).seq
    (j := 9+(measureTicks (rawWidth H)+3))
    (F := saveWrites dst ∪ (countWrites ∪ advanceWrites))
    (next := fun u => Progress x H (i.val+1) j u ∧ WordsAt u dst (qw (x.q i))) (by
      rintro v f ⟨num, den, small⟩
      apply (save_run l i ((f 211 (by simp)).trans prog.index)
        ((f 252 (by simp)).trans h.dst) num den small).seq
      intro z g saved
      have keep (r : ℕ) (lo : 200 ≤ r) (hi : r ≤ 255) : z r = m r := by
        apply (frame_union_trans f g)
        have := l.qsHigh
        simp only [saveWrites, Finset.mem_union, mem_temps, mem_rg]
        omega
      exact tail_run l i hj
        ⟨(keep 211 (by decide) (by decide)).trans prog.index,
         (keep 210 (by decide) (by decide)).trans prog.counter,
         (keep 212 (by decide) (by decide)).trans prog.peak, prog.small⟩ saved small)
  apply path.mono _ le_rfl (fun _ _ out => out)
  intro r hr
  change r ∈ oneWrites dst
  simp only [saveWrites, countWrites, Setup.loopWrites, advanceWrites, Finset.mem_union,
    mem_rg, mem_temps, Finset.mem_insert, Finset.mem_singleton] at hr
  rw [oneWrites, Finset.mem_union, mem_bank, mem_rg]
  omega

#print axioms body
#print axioms one_step

end CVPRelease.VarianceRAM
