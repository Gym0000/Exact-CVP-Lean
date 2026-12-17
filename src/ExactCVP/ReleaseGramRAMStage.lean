import ExactCVP.ReleaseGramRAMAdvance

/-! # Refinement of GramCore.step, including the extra target -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)
open GramCore (Table step)

variable {W : Window} {s u : Mem} {p q m n w k : ℕ} {A : Data m n} {t : Column m}
  {T : Table m n}

theorem step_fits (i : Fin n) (hx : Small w A t) (hy : ScaleFits w T) :
    ScaleFits (projectWidth w m) (step A t i T) := by
  have he := dot_bits (hy.2.1 i) (hx.1 i)
  refine ⟨he.trans (dot_le_project w m), ?_,
    project_bits _ he (hy.2.1 i) hx.2 hy.2.2⟩
  intro j
  simp only [GramCore.step]
  split
  · exact project_bits _ he (hy.2.1 i) (hx.1 j) (hy.2.1 j)
  · exact fun a => (hy.2.1 j a).trans ((word_le_dot w m).trans (dot_le_project w m))

/-- The diagonal, suffix and target are computed in the same memory.
The footprint starts strictly after the pivot unless m is zero. -/
theorem stage_exact (i : Fin n) (lay : GramLayout W p q m n)
    (input : Snapshot p q A t T i.val s)
    (hx : Small w A t) (hy : ScaleFits w T) (width : 3*w ≤ W.width) :
    ∃ u, ExactRun W stageText s u (stageTicks m (n-i.val))
        (stageWrites (p+(i.val+1)*m) m (n-i.val)) ∧
      Snapshot p q A t (step A t i T) (i.val+1) u := by
  obtain ⟨a, b, first, second, ready⟩ := prepare_batch i lay input hx hy width
  have he := dot_bits (hy.2.1 i) (hx.1 i)
  obtain ⟨c, call, written⟩ := batch_exact (lay.batch i) ready hy.1 he
    (hy.2.1 i) (hx.rest i) (hy.2.rest i) width
  have eq (a : ℕ) : a+(i.val+1)*m = a+i.val*m+m := by rw [Nat.succ_mul, Nat.add_assoc]
  have endLayout := lay.batch i
  rw [eq p] at endLayout
  obtain ⟨u, last, next, denom, count⟩ := finish_exact endLayout written.output.dim
    written.output.pivot written.output.scale written.output.count
    (he.trans (dot_fits (lay.diagonal i).dim (by omega))) (by omega)
  have low : ({25,211,214,216} : Finset ℕ) ⊆ stageLocal := by
    intro x h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rw [mem_stageLocal]
    omega
  have sub : stageLocal ⊆ stageWrites (p+(i.val+1)*m) m (n-i.val) := Finset.subset_union_left
  have full := (first.enlarge sub).seq ((second.enlarge sub).seq
    ((call.enlarge (batch_sub_stage ..)).seq (last.enlarge (Finset.Subset.trans low sub))))
  have out : TableAt u (p+(i.val+1)*m)
      (projections T.denom (dot (T.cols i) (A i)) (T.cols i)
        (remaining A t i) (remaining T.cols T.target i)) := by
    have := lay.pLow
    exact fun j z => ((last.frame.mono low) _ (by rw [mem_stageLocal]; omega)).trans
      (written.output.ys j z)
  refine ⟨u, full, (last.frame 210 (by simp)).trans written.output.dim, ?_,
    (last.frame 212 (by simp)).trans written.output.original, denom, ?_,
    input.xs.original lay i full.frame, reassemble i lay.pLow input.ys full.frame out⟩
  · rw [eq p]
    exact next
  · rw [show n-(i.val+1) = n-i.val-1 by omega]
    exact count

theorem stage_runs (i : Fin n) (lay : GramLayout W p q m n)
    (input : Snapshot p q A t T i.val s) (hx : Small w A t) (hy : ScaleFits w T)
    (width : 3*w ≤ W.width) :
    Runs W stageText s (stageTicks m (n-i.val)) (stageWrites (p+(i.val+1)*m) m (n-i.val))
      (Snapshot p q A t (step A t i T) (i.val+1)) := by
  obtain ⟨_, path, out⟩ := stage_exact i lay input hx hy width
  exact path.runs out

theorem stage_placed {P : Prog} {z : RamState} (i : Fin n) (lay : GramLayout W p q m n)
    (input : Snapshot p q A t T i.val z.mem) (hx : Small w A t) (hy : ScaleFits w T)
    (width : 3*w ≤ W.width) (live : z.halted = false) (here : At P z.pc (stageProgram z.pc)) :
    ∃ u, Placed W P z u stageText (stageTicks m (n-i.val))
      (stageWrites (p+(i.val+1)*m) m (n-i.val)) (Snapshot p q A t (step A t i T) (i.val+1)) := by
  obtain ⟨_, path, out⟩ := stage_exact i lay input hx hy width
  exact place path out live here

#print axioms stage_runs
#print axioms stage_placed

end CVPRelease.GramRAM
