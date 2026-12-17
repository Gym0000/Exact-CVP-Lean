import ExactCVP.ReleaseAuxRateMeasure

/-! # Boundary checks at real counts and physical addresses -/

namespace CVPRelease.AuxRate.Boundary
open LinftySVP.Algorithm (Program Memory State)
open AuxFinish.Test (zeroProblem zeroOld zeroSaved zeroTail overlay outside overlaid)
open ForestArgs (emitArgs)
open RSA.RAM.Lib
open CVP

theorem smallest :
    copies 0 0 = 112 ∧ cap 0 0 = 1 ∧ slots 0 0 = 112 ∧ Extra 1 = 20 := by
  decide

theorem counts :
    copies 4 0 = 768 ∧ cap 4 0 = 256 ∧ slots 4 0 = 196608 ∧
    slots 4 1 = 425984 := by decide

theorem oversaved (n d L : ℕ) (large : n ≤ 16*d) :
    quota (residual (fun _ => d)) n L = slots n 0 := by
  simp [quota,residual,Nat.sub_eq_zero_of_le large]

theorem huge (i j k : ℕ) :
    let u : ForestLoop.Batch := ⟨0,3,7,9,2^i,2^j,2^k⟩
    AuxRows.next u.n 2 (2^k) + 8 + AuxFinish.growth u (2^k) =
      2^k + (36 + 2^(j+i)*12 + 2^(j+k)) := by
  intro u
  rw [end_eq,pow_add,pow_add]
  rfl

theorem negative {a : Frame} {b : ℕ} (h : Sizes a b)
    {rs} (mem : rs ∈ a.raw.support) {x} (row : x ∈ rs)
    (j) (cell : x j = -((2:ℤ)^b)) : False := by
  have fit := h.roots rs mem x row j
  rw [cell,Int.natAbs_neg,Int.natAbs_pow,show Int.natAbs 2 = 2 from rfl,Nat.size_pow] at fit
  omega

/-- Zero-dimensional selection, no children, arbitrary instruction offset.
The index still comes from the actual projector at the original rank. -/
def empty (pc : ℕ) : Frame :=
  ⟨0,4,0,(Projector.step zeroProblem.A 0 4).index,265,pc,
    fun j => Fin.elim0 j,zeroProblem.y,2,zeroProblem.A,zeroProblem.t,0,[],zeroProblem⟩

theorem no_rows (pc : ℕ) : (empty pc).next = 265 ∧ Roots (empty pc) 0 := by
  have hk : (empty pc).k = 0 := Nat.eq_zero_of_le_zero (empty pc).hk
  constructor
  · rw [Frame.next,hk]
    rfl
  · exact fun _ _ _ _ j => Fin.elim0 j

def bank (i : ℕ) : List ℤ := [4,0,0,0,i,6,273,1]

noncomputable def initial (s : Memory) (pc time peak : ℕ) : State :=
  ⟨pc+271,overlay ((zeroOld s).update 150 0) 140 (bank (empty pc).i),false,time,peak⟩

theorem start (s : Memory) (tail : Guest.Clean 273 s) (p : FreshForest.Ports)
    (pc time peak : ℕ) : Start (empty pc) p (initial s pc time peak) := by
  let z := initial s pc time peak
  have same (j : ℕ) (hi : 256 < j) : z.mem j = zeroOld s j := by
    refine (outside _ 140 (bank (empty pc).i) j (.inr (by
      rw [show (bank (empty pc).i).length = 8 from rfl];omega))).trans ?_
    simp [Finsupp.update_apply,show j ≠ 150 by omega]
  have base : (empty pc).args.f = 273 := by
    change (empty pc).next + 8 = 273
    rw [(no_rows pc).1]
  refine ⟨(by decide : 0 < 4),rfl,?_,?_,?_,?_,?_,rfl,rfl⟩
  · have h := overlaid ((zeroOld s).update 150 0) 140 (bank (empty pc).i)
    change WordsAt z.mem 140 (bank (empty pc).i) at h
    have len : (bank (empty pc).i).length = 8 := rfl
    exact ⟨h ⟨0,by omega⟩,h ⟨1,by omega⟩,h ⟨2,by omega⟩,h ⟨3,by omega⟩,h ⟨4,by omega⟩,
      h ⟨5,by omega⟩,(h ⟨6,by omega⟩).trans (congrArg (fun n : ℕ => (n:ℤ)) base.symm),h ⟨7,by omega⟩⟩
  · rw [base]
    exact fun j le => (same j (by omega)).trans (zeroTail tail j le)
  · change z.mem 150 = 0
    exact (outside _ 140 (bank (empty pc).i) 150 (.inr (by decide : 140+8 ≤ 150))).trans (by simp)
  · intro h
    exact False.elim ((Nat.lt_irrefl 0) h)
  · rw [(no_rows pc).1]
    have old := zeroSaved s
    exact ⟨old.toSources.keep (fun j lo _ => same j lo),
      fun j => (same _ (by omega)).trans (old.block j)⟩

/-- Actual vacant dispatch through the selector. No shared reader or
hypothesis about the number of supported roots is supplied. -/
theorem relocated (s : Memory) (tail : Guest.Clean 273 s) (p : FreshForest.Ports)
    (front back : Program) (time peak : ℕ) :
    let pc := front.length
    let a := empty pc
    let z := initial s pc time peak
    let P := front ++ (program pc ++ back)
    ∃ μ, Result a P z z.mem (a.forest p P.length + (a.batch.slots+1)*selection (measure a))
        ((a.batch.slots+1)*Extra (measure a) + a.batch.count*a.step) μ := by
  intro pc a z P
  have loc : Guest.Placed P pc (program pc) := AuxFinish.Test.site program front back
  rw [text_eq] at loc
  have site := Compile.placed_right loc
  rw [ScheduleRAM.code_length,prefix_size] at site
  exact physical (measure_sizes a) (start s tail p pc time peak) site


/-- Exercise the rate bound on a real eight-row input with repeated
signed roots, unused slots, and a dirty gap just below the cursor. -/
theorem signed (s : Memory) (tail : Guest.Clean 330 s) (front back : Program)
    (time peak : ℕ) :
    let P := front ++ (AuxFinish.program front.length ++ back)
    let t := AuxFinish.Test.eightBatch
    let old := AuxFinish.prepared (AuxFinish.Test.initial s)
    let a := AuxFinish.Test.state t old TabSelect.Test.xs 330 front.length time peak
    let b := front.length.size+10
    ∃ z j, LinftySVP.Algorithm.run P j a = PMF.pure z ∧
      j ≤ (t.slots+1)*selection b ∧ z.time ≤ time + (t.slots+1)*selection b ∧
      z.mem 117 = 8 ∧ z.mem 41 = 5 ∧ z.mem 218 = 362 ∧ z.mem 113 = 370 ∧
      WordsAt z.mem 362 [-1,2,-2,0,1] ∧ z.mem 329 = s 329 := by
  intro P t old a b
  obtain ⟨_,_,z,j,e,law,_,_,_,_,_,num,out,ptr,free,_,cells,_,_,_,kept⟩ :=
    AuxFinish.Test.relocated s tail front back time peak
  have h : Small t 6 10 := by
    change Small AuxFinish.Test.eightBatch 6 10
    constructor <;> decide
  have hb : 10 ≤ b := Nat.le_add_left ..
  have small : Small t 6 b :=
    ⟨h.rank.trans hb,h.base.trans (by omega),h.step.trans hb,h.count.trans hb,h.slots.trans hb⟩
  have bound : AuxFinish.clock 330 front.length 2 1 8 5 ≤ (t.slots+1)*selection b := by
    have bound := finish_le (m := 2) (w := 5) (pc := front.length) small
      (by omega) (by omega) (by unfold b;omega)
    exact (AuxFinish.clock_mono front.length 2 1 (G := 330) (H := AuxFinish.Test.eightBatch.last 6)
      (u := 8) (U := AuxFinish.Test.eightBatch.slots) (by decide) (by decide) le_rfl).trans bound
  have ct : ForestLoop.cursor a = 330 := AuxFinish.Test.state_cursor ..
  have w : AuxFinish.Test.problem.width TabSelect.Test.xs = 5 := TabSelect.Test.sample_cost.1
  have steps := e.ticks_le
  have clock := e.time
  erw [ct,w] at steps clock
  exact ⟨z,_,law,steps.trans bound,clock.trans (Nat.add_le_add_left bound _),num,out,ptr,free,
    cells,kept⟩

#print axioms smallest
#print axioms counts
#print axioms huge
#print axioms negative
#print axioms relocated
#print axioms signed
end CVPRelease.AuxRate.Boundary
