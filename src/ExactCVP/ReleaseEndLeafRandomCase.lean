import ExactCVP.ReleaseEndLeafHigh
import ExactCVP.ReleaseEndLeafCases

/-! # A live consumer after a fresh sample in the same host -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm (init deterministicState step_deterministic run_one run_add)

namespace Boundary

def three : Request 0 3 3 1 :=
  ⟨CenterBits.testBasis,by decide,fun _ => Exact.zero,Exact.integer 1,1,0,0,
    PickRow.Boundary.records,by decide,CenterBits.testKey⟩

/-- The very next caller instruction dereferences the returned pointer.
The clock and PC take an ordinary paid load step. -/
theorem next_load {P : Program} {v : State} {dst : ℕ} {z : ℤ}
    (live : v.halted = false) (fetch : P[v.pc]? = some (.load 20 214))
    (dest : v.mem 214 = (dst : ℤ)) (first : v.mem dst = z) :
    ∃ u, run P 1 v = PMF.pure u ∧ u.mem 20 = z ∧ u.pc = v.pc+1 ∧
      u.time = v.time + instructionCost v.mem (.load 20 214) := by
  refine ⟨deterministicState v (.load 20 214),?_,?_,rfl,rfl⟩
  · rw [run_one,step_deterministic P v _ live fetch (by simp) (by simp)]
  · change (v.mem.update 20 (v.mem (v.mem 214).toNat)) 20 = z
    simp [dest,first]

private theorem one_more {P : Program} {s v w : State} {k : ℕ}
    (path : v ∈ (run P k s).support) (one : run P 1 v = PMF.pure w) :
    w ∈ (run P (k+1) s).support := by
  rw [run_add,PMF.mem_support_bind_iff]
  exact ⟨v,path,by rw [one,PMF.mem_support_pure_iff]⟩

/-- A consumer load after any positive-dimensional fresh leaf. -/
theorem consumer_load {d r D k p dst H Y : ℕ} {q : Request d r D k} {a : Bases}
    {P : Program} {s : State} {ret : Sample q → State} {rev : Sample q → ℕ}
    (pos : 0 < 15*d+r) (e : FreshExecution P s q a p dst H Y ret rev)
    (get : P[s.pc+539]? = some (.load 20 214)) (t : Sample q) :
    let ticks := TapeRAM.tapeTicks q.reader.count + (bill q s ret rev t).ticks
    ∃ w, w ∈ (run P (ticks+1) s).support ∧ run P 1 (ret t) = PMF.pure w ∧
      w.pc = s.pc+540 ∧ w.mem 20 = q.reader.read q.M t ⟨0,pos⟩ ∧
      w.time = (ret t).time + instructionCost (ret t).mem (.load 20 214) := by
  intro ticks
  obtain ⟨_,path,pc,live,out,_⟩ := e.returned t
  have fetch : P[(ret t).pc]? = some (.load 20 214) := by rw [pc]; exact get
  have first : (ret t).mem dst = q.reader.read q.M t ⟨0,pos⟩ := out.all ⟨0,pos⟩
  obtain ⟨w,one,word,step,time⟩ := next_load live fetch out.args.dest first
  exact ⟨w,one_more path one,one,step.trans (congrArg (·+1) pc),word,time⟩

/-- The tape, temporary vector and destination may start with arbitrary
garbage. At 556 the caller reads the first returned word. This checks all
tapes, including the all-ones outcome with both fallbacks. -/
theorem fresh (old : Memory) (tail : Program) :
    let a := packed three.base
    let p := matrixBase three.base
    let dst := destBase three.base
    let P := host 17 freshText (.load 20 214 :: tail)
    ∃ m, (∀ i : Fin three.reader.count, m (a.src+i.val) = old (a.src+i.val)) ∧
      (∀ j, dst ≤ j → m j = old j) ∧
      let s := {init m with pc := 17}
      ∃ ret rev, FreshExecution P s three a p dst 1 2 ret rev ∧
        WordsAt (ret (fun _ => true)).mem dst [3,-3,1] ∧
        ∀ t : Sample three,
          let k := TapeRAM.tapeTicks three.reader.count + (bill three s ret rev t).ticks
          ∃ w, w ∈ (run P (k+1) s).support ∧ run P 1 (ret t) = PMF.pure w ∧
            w.pc = 557 ∧ w.mem 20 = three.reader.read three.M t 0 ∧
            w.time = (ret t).time + instructionCost (ret t).mem (.load 20 214) := by
  intro a p dst P
  obtain ⟨m,h,tape,_,dirty⟩ := packed_fresh_input three old
  refine ⟨m,tape,dirty,?_⟩
  intro s
  have base : three.base.leaf = PickRow.Boundary.test (fun _ => false) := sample_eq (fun _ => false)
  have fields : PickRow.Chart three.base.leaf 1 := by rw [base]; exact PickRow.Boundary.chart _
  have small : three.base.leaf.Small 2 := by rw [base]; exact PickRow.Boundary.small _
  obtain ⟨ret,rev,e⟩ := fresh_placed (s := s) (packed_fresh_layout three)
    (by change 0 < Exact.integer 1; decide) (by decide) small fields h rfl
    (host_at 17 freshText (.load 20 214 :: tail))
  refine ⟨ret,rev,e,?_,?_⟩
  · obtain ⟨_,_,_,leaf⟩ := e.leaf (fun _ => true)
    have value : vw (marked exhausted) = [3,-3,1] :=
      exhausted_read (a := packed three.base) leaf.reader.result
    rw [← value]
    exact leaf.result.words
  · have fetch : P[556]? = some (.load 20 214) := by
      let C := shortHost 17 (fragment ctl (lowered freshText) 17)
      have len : C.length = 556 := by
        simp only [C,shortHost,List.length_append,List.length_replicate,
          LinftySVP.Algorithm.Structured.fragment_length,fresh_size]
      change (C ++ (.load 20 214 :: tail))[556]? = _
      rw [List.getElem?_append_right (by omega),len]
      rfl
    exact consumer_load (by decide) e fetch

#print axioms three
#print axioms next_load
#print axioms fresh

end Boundary
end CVPRelease.EndLeaf
