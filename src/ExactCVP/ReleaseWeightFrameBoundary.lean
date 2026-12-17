import ExactCVP.ReleaseWeightFrameEnd

/-! # A nonzero placement with a real count test in the continuation -/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

namespace Boundary
open LinftySVP.Algorithm (init run_add)
open ScaledWeights.Boundary (X y after rank rep reference)
open WeightJoin.Boundary (rows target pos)
open WindowTable.Boundary (initial start resident dirty)

/-- Offset zero and the three instructions after the image belong to the host. -/
def host : Program := ([.halt] ++ program 1) ++ [.jmpPos 150 469,.const 99 0,.const 99 1]

theorem code : At host 1 (program 1) :=
  (LinftySVP.Algorithm.Structured.At.self host).left.right

theorem test : host[467]? = some (.jmpPos 150 469) := by
  have h := (LinftySVP.Algorithm.Structured.At.self host).right 0 (by decide)
  simp only [List.length_append,length,List.length_cons,List.length_nil,Nat.zero_add,
    Nat.add_zero] at h
  exact h

/-- The dirty example starts with -27 and -21, a changed denominator,
unequal ranks, two exact cutoffs and two equal minimizing rows.
The zero-mass row at the start is retained. -/
theorem dirty_execution (v : Memory) :
    ∃ z j b, Execution host (initial v) z j 300 X y 4 1 rows 1 ∧
      run host j (initial v) = PMF.pure z ∧ z.pc = 467 ∧ z.halted = false ∧
      WordsAt z.mem 150 [4,330,310,2,1] ∧ z.mem 156 = 1 ∧ z.mem 113 = 334 ∧
      WordsAt z.mem 310 [-2,1,4,1] ∧ WordsAt z.mem 326 [0,128,0,128] ∧
      WordsAt z.mem 330 [0,128,128,256] ∧ z.mem 25 = 256 ∧
      z.mem 56 = -27 ∧ z.mem 57 = -21 ∧ z.mem 217 = 9 ∧ z.mem 218 = 7 ∧
      z.mem 334 = v 334 ∧ z.mem 299 = v 299 ∧ z.mem 155 = v 155 ∧
      z.mem 157 = v 157 ∧ z.mem 158 = v 158 ∧
      (∀ J M, Reader 300 X y 4 (request after (by decide : 1 ≤ 15*0+2)
        target WeightJoin.Boundary.variance 1 0 J rows pos M) z.mem) ∧
      (∃ beg mid i, Visit host (initial v) beg mid z j i 300 X y 4 1 rows pos 1 ∧
        beg.pc = 11 ∧ mid.pc = 463 ∧ mid.mem 150 = 0 ∧ run host 4 mid = PMF.pure z) ∧
      run host (j+1) (initial v) = PMF.pure b ∧ b.pc = 469 ∧ b.mem = z.mem := by
  have eq : variance (initial v).mem = WeightJoin.Boundary.variance := WindowTable.Boundary.value v
  have hq : 0 < variance (initial v).mem := by rw [eq]; decide
  obtain ⟨z,j,out,hosts⟩ := placed (s := initial v) WindowTable.Boundary.layout
    (WindowTable.Boundary.input v) rep rank (by decide) (fun _ => hq) rfl
  have x := hosts host code
  obtain ⟨beg,mid,i,visit⟩ := x.breakpoint pos
  obtain ⟨b,law,_,mem,pc,_⟩ := x.dispatch (target := 469) test
  have p := out.ports
  have h := out.built pos
  have tab := (h.series (ScaledWeights.at_cut rep rank (by decide)) hq).shared
  rw [eq,reference] at tab
  have tab4 : WeightJoin.Shared 314 7 WeightJoin.Boundary.table z.mem := tab
  have cells := tab4.sum
  rw [WeightJoin.Boundary.list_eq] at cells
  obtain ⟨a0,a1,a2,a3⟩ := WeightJoin.Boundary.lookup_eq
  have old (i : ℕ) (ok : i = 155 ∨ i = 157 ∨ i = 158 ∨ i = 299 ∨ i = 334) :
      z.mem i = v i := by
    have keep : z.mem i = (initial v).mem i := x.paid.frame i (by
      rw [mem_writes]
      change ¬ ((20 ≤ i ∧ i < 49) ∨ i = 113 ∨ (150 ≤ i ∧ i ≤ 154) ∨ i = 156 ∨
        (200 ≤ i ∧ i < 240) ∨ i = 256 ∨ 300 ≤ i ∧ i < 334)
      omega)
    refine keep.trans ?_
    change start v i = v i
    rcases ok with rfl | rfl | rfl | rfl | rfl <;>
      simp [start,dirty,resident,Finsupp.update_apply]
  refine ⟨z,j,b,x,x.paid.returned,x.paid.pc,x.paid.live,p.readback.1,p.cut,p.free,
    ?_,?_,?_,tab4.last.symm.trans (cells 3),x.frame.raw.1.trans ?_,x.frame.raw.2.trans ?_,
    h.entry.header.num.trans ?_,h.entry.header.den.trans ?_,
    old _ (by decide),old _ (by decide),old _ (by decide),old _ (by decide),old _ (by decide),
    ?_,⟨beg,mid,i,visit,visit.entryPC,visit.endPC,visit.saved.zero,visit.exports.returned⟩,
    law,pc,mem⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨h.entry.children (0 : Fin 4) 0,h.entry.children (1 : Fin 4) 0,
      h.entry.children (2 : Fin 4) 0,h.entry.children (3 : Fin 4) 0⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨(tab4.weight 0).trans (by rw [a0]; rfl),(tab4.weight 1).trans (by rw [a1]; rfl),
      (tab4.weight 2).trans (by rw [a2]; rfl),(tab4.weight 3).trans (by rw [a3]; rfl)⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨cells 0,cells 1,cells 2,cells 3⟩
  · change start v 56 = -27
    simp [start,Finsupp.update_apply]
  · change start v 57 = -21
    simp [start]
  · rw [eq]; rfl
  · rw [eq]; rfl
  · intro J M
    exact out.every_matrix rep rank (by decide) pos (by decide)
      (eq.trans (by decide)) J M

/-- A dirty count test with no installed Gram inputs, variance, or child array. -/
noncomputable def emptyStart (v : Memory) : State :=
  let a := (((v.update 211 265).update 216 3).update 217 0).update 245 8
  {init ((a.update 150 71).update 233 0) with pc := 1}

theorem empty_execution (v : Memory) :
    ∃ z b, run host 10 (emptyStart v) = PMF.pure z ∧ z.pc = 467 ∧ z.halted = false ∧
      WordsAt z.mem 150 [0,265,265,3,8] ∧ z.mem 156 = 0 ∧ z.mem 113 = 265 ∧
      (∀ i ≤ 10, ∀ t ∈ (run host i (emptyStart v)).support, ∀ d, 256 < d → t.mem d = v d) ∧
      (Guest.Clean 265 v → Guest.Clean (z.mem 113).toNat z.mem) ∧
      run host 11 (emptyStart v) = PMF.pure b ∧ b.pc = 468 ∧ b.mem = z.mem := by
  let s := emptyStart v
  have old (d : ℕ) (hd : 256 < d) : s.mem d = v d := by
    simp [s,emptyStart,init,FasterSVP.RAM.init,Finsupp.update_apply,show d ≠ 233 by omega,
      show d ≠ 150 by omega,show d ≠ 245 by omega,show d ≠ 217 by omega,
      show d ≠ 216 by omega,show d ≠ 211 by omega]
  obtain ⟨z,_,ret,pc,on,p,zero,free,frame,tail,resume⟩ :=
    empty_placed (s := s) (P := host) (l := 3) (k := 0) (n := 8) (f := 265)
      0 (by decide) (by decide) (by simp [s,emptyStart,init,FasterSVP.RAM.init,Finsupp.update_apply])
      (by simp [s,emptyStart,init,FasterSVP.RAM.init,Finsupp.update_apply]) (by simp [s,emptyStart,init,FasterSVP.RAM.init,Finsupp.update_apply])
      (by simp [s,emptyStart,init,FasterSVP.RAM.init]) (by simp [s,emptyStart,init,FasterSVP.RAM.init,Finsupp.update_apply]) rfl code
  have addr : z.pc = 467 := pc
  have fetch : host[z.pc]? = some (.jmpPos 150 469) := by rw [addr]; exact test
  refine ⟨z,testState 150 469 z,ret,addr,on,p.readback.1,p.cut,free,
    fun i hi t ht d hd => (frame i hi t ht d hd).trans (old d hd),?_,?_,?_,rfl⟩
  · intro fresh
    exact tail fun d hd => (old d (by omega)).trans (fresh d hd)
  · exact (resume 1).trans (test_run on fetch)
  · rw [LinftySVP.Algorithm.Structured.testState_pc,zero,addr]; decide

#print axioms host
#print axioms code
#print axioms test
#print axioms dirty_execution
#print axioms empty_execution

end Boundary
end CVPRelease.WeightFrame
