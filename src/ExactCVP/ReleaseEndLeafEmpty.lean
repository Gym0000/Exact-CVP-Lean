import ExactCVP.ReleaseEndLeafPlaced

/-! # The empty-child path, including its actual memory access trace -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open Chunks (Access indirect)
open LinftySVP.Algorithm (run_add)

variable {n dst : ℕ} {m u : Memory} {W : Window} {P : Program} {s : State}

/-- Seven register writes then the unscaled kernel with zero active columns. -/
def zeroLog (dst n : ℕ) : Edge.Log :=
  List.replicate 7 none ++ MatVec.schedule dst dst dst 1 (0 : MatVec.Mat n 0) 0

def emptyLog (dst n : ℕ) : Edge.Log := [none] ++ (zeroLog dst n ++ [none,none])

def emptyTicks (n : ℕ) := 1 + (7 + MatVec.ticks n 0) + 2

theorem emptyTicks_eq (n : ℕ) : emptyTicks n = 18 + 15*n := by
  rw [emptyTicks, (MatVec.rate n 0).1]
  ring

theorem zeroLog_length (dst n : ℕ) : (zeroLog dst n).length = 7 + MatVec.ticks n 0 := by
  rw [zeroLog,List.length_append,List.length_replicate,MatVec.schedule_length]

theorem emptyLog_length (dst n : ℕ) : (emptyLog dst n).length = emptyTicks n := by
  simp only [emptyLog,List.length_append,zeroLog_length,List.length_cons,List.length_nil,emptyTicks]
  omega

/-- Erasing direct instructions leaves exactly one descending zero store
at each address, even if the previous value there was already zero. -/
theorem empty_stores (dst n : ℕ) :
    (emptyLog dst n).filterMap id =
      ((List.range n).reverse.map fun i => Access.write (dst+i) 0) := by
  let f := MatVec.rowLog dst dst dst 1 (0 : MatVec.Mat n 0) 0
  have loop (j : ℕ) (hj : j ≤ n) :
      (Edge.loopLog f j hj).filterMap id =
        ((List.range j).reverse.map fun i => Access.write (dst+i) 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have row (i : Fin n) : (f i).filterMap id = [Access.write (dst+i.val) 0] := by
        simp [f,MatVec.rowLog,MatVec.dotLog,Edge.loopLog,MatVec.product]
      rw [Edge.loopLog, List.range_succ, List.reverse_append, List.map_append]
      simp only [List.filterMap_append, row, ih (Nat.le_of_succ_le hj)]
      simp
  simpa [emptyLog,zeroLog,MatVec.schedule,f] using loop n le_rfl

theorem empty_kernel (high : 256 < dst) (bound : dst+n ≤ W.hi)
    (dim : m 248 = (n : ℤ)) (dest : m 219 = (dst : ℤ)) :
    ∃ u, Edge.ExactRun W emptyText m u (7 + MatVec.ticks n 0) (tailWrites dst n) ∧
      Edge.RowAt u dst (0 : MatVec.Vec n) ∧ Edge.Observed emptyText m (zeroLog dst n) := by
  have lay : MatVec.Layout W dst dst dst n 0 :=
    ⟨high,high,high,by omega,by omega,bound,by simp [rg],by simp [rg]⟩
  obtain ⟨v, moves, args⟩ := zero_exact high bound dim dest
  obtain ⟨z, path, words, log⟩ := MatVec.reject_exact (b := false) (w := 0)
    lay args (by decide) (Nat.zero_le _)
  have obs : Edge.Observed (block zeroOps) m (List.replicate 7 none) :=
    Edge.Observed.ops zeroOps (by simp [zeroOps, Named.Op.lower]) rfl
  exact ⟨z, (moves.enlarge Finset.subset_union_left).seq (path.enlarge Finset.subset_union_right),
    words,obs.seq moves rfl log⟩

/-- Follow the actual false branch and the two instructions that jump
over the nonempty text. The test itself performs no indirect access. -/
theorem empty_observed (zero : m 211 = 0)
    (path : Edge.ExactRun W emptyText m u (7 + MatVec.ticks n 0) (tailWrites dst n))
    (log : Edge.Observed emptyText m (zeroLog dst n)) :
    Edge.Observed dispatch m (emptyLog dst n) := by
  intro host start hm live code
  obtain ⟨head, branch, back, _⟩ := Returning.if_parts code
  change host[start.pc]? = some (.jmpPos 211 (start.pc+(lowered emptyText).size+3)) at head
  let x := testState 211 (start.pc+(lowered emptyText).size+3) start
  have pc : x.pc = start.pc+1 := by simp [x,LinftySVP.Algorithm.Structured.testState_pc,hm,zero]
  have here : At host x.pc (fragment ctl (lowered emptyText) x.pc) := pc ▸ branch
  obtain ⟨v, _, exitPc, running, span⟩ := path.steps x hm
  have edge : At host v.pc [.const ctl 1,
      .jmpPos ctl (start.pc+(lowered emptyText).size+3+(lowered text).size)] := by
    rw [exitPc,pc]
    exact back
  have ret : run host (zeroLog dst n).length x = PMF.pure v := by
    rw [zeroLog_length]
    exact (span host rfl here _ le_rfl).run
  exact (Chunks.Follows.jump head).append (test_run live head)
    ((log host x hm rfl here).append ret (Chunks.Follows.transfer (running rfl) edge))

theorem empty_exact (high : 256 < dst) (bound : dst+n ≤ W.hi) (zero : m 211 = 0)
    (dim : m 248 = (n : ℤ)) (dest : m 219 = (dst : ℤ)) :
    ∃ u, Edge.ExactRun W dispatch m u (emptyTicks n) (tailWrites dst n) ∧
      Edge.RowAt u dst (0 : MatVec.Vec n) ∧ Edge.Observed dispatch m (emptyLog dst n) := by
  obtain ⟨u,path,out,log⟩ := empty_kernel high bound dim dest
  have off : ¬ 0 < m 211 := by omega
  have small : bits (m 211) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
  have ctrl : ctl ∈ tailWrites dst n :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (MatVec.mem_scratch.mpr (by
      exact .inr (.inr (.inr rfl)))))
  have branch : Build.Trace W (tailWrites dst n) dispatch m (u.update ctl 1) (emptyTicks n) :=
    Build.Trace.ifNonpos (r := r[211]) off (show 256 < W.hi by omega) small ctrl
      ⟨path.steps,path.frame,path.writes⟩
  refine ⟨_,⟨branch.steps,branch.frame,branch.writes⟩,?_,empty_observed zero path log⟩
  intro i
  rw [Finsupp.update_apply,ite_eq_right (show dst+i.val ≠ ctl by change dst+i.val ≠ 256; omega)]
  exact out i

theorem no_load (log : Chunks.Follows P s (emptyLog dst n)) :
    ∀ j < emptyTicks n, ∀ v ∈ (run P j s).support, MatVec.ZeroStore dst n (indirect v.mem P[v.pc]?) := by
  have all : ∀ e ∈ emptyLog dst n, MatVec.ZeroStore dst n e := by
    have noneOk : MatVec.ZeroStore dst n none := .inl rfl
    rw [emptyLog, List.forall_mem_append, List.forall_mem_append, zeroLog, List.forall_mem_append]
    exact ⟨by simp [noneOk], ⟨by simp [noneOk],MatVec.empty_accesses dst dst dst n 1⟩,by simp [noneOk]⟩
  intro j hj v hv
  have len : j < (emptyLog dst n).length := by rwa [emptyLog_length]
  rw [log j len v hv]
  exact all _ (List.getElem_mem len)

#print axioms emptyTicks
#print axioms empty_stores
#print axioms empty_exact
#print axioms no_load

end CVPRelease.EndLeaf
