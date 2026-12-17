import ExactCVP.ReleaseAuxFinishBoundary

/-! Zero logical count, zero stride with positive count, and a negative
signed margin. Each test executes the relocated return text. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

namespace Test

open TabAllocate.Minimum (X y A t c rep)
def zeroProblem : Problem 0 0 := ⟨265,265,c,X 0,y,A 0,t,3/7,rep 0⟩
def zeroBatch : Batch := ⟨0,0,0,0,3,1,273⟩
def nilRow : Coeff 0 := fun _ => 0
noncomputable def zeroOld (s : Memory) := overlay s 265 zeroProblem.fields

theorem zeroSaved (s : Memory) : zeroProblem.Saved 265 (zeroOld s) :=
  ⟨⟨by decide,by decide,by decide,by decide,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩,
    overlaid s 265 zeroProblem.fields⟩

theorem zeroTail {s : Memory} (tail : Guest.Clean 273 s) : Guest.Clean 273 (zeroOld s) :=
  fun j hj => (outside _ _ _ _ (.inr hj)).trans (tail j hj)

theorem empty (s : Memory) (tail : Guest.Clean 273 s) (front back : Program) :
    let P := front ++ (program front.length ++ back)
    let a := state zeroBatch (zeroOld s) [] 273 front.length 17 8
    ∃ b z j, Execution P zeroBatch zeroProblem [] a b z j ∧
      z.mem 41 = 0 ∧ z.mem 218 = 273 ∧ z.mem 113 = 273 ∧
      TrimRAM.readRows 0 z.mem = [] ∧ Guest.Clean 273 z.mem ∧
      ∀ k ≤ 24+j, ∀ v ∈ (run P k a).support, ∀ q > 256, v.mem q = a.mem q := by
  intro P a
  have r : ForestLoop.Ready zeroBatch (zeroOld s) 0 0 [] a :=
    ready (by decide) (by decide) (by decide) (by decide) (zeroTail tail) ..
  obtain ⟨b,z,j,e⟩ := placed r (D := zeroProblem) (zeroSaved s) (site program front back)
  have eq : cursor a = 273 := state_cursor ..
  have out := e.result
  rw [eq] at out
  refine ⟨b,z,j,e,out.count,out.ptr,out.free,out.read,out.tail,?_⟩
  intro k hk v hv q hq
  obtain ⟨_,fr,_,_,after⟩ := e.prefixes r k hk v hv
  by_cases h : q < cursor a
  · exact fr.old q hq h
  · exact (after q (by simpa [TabAllocate.capacity] using le_of_not_gt h)).trans
      (r.clean _ (le_of_not_gt h)).symm

theorem triples : zeroProblem.select [nilRow,nilRow,nilRow] = [nilRow] := by
  rw [Problem.select,TabSelect.answer,TabSelect.all_kept,TabAllocate.distinct_empty_tuple]
  intro x _ z _
  rw [show x = z from Subsingleton.elim ..]
  apply le_add_of_nonneg_right
  rw [TableRows.margin_eq]
  change 0 ≤ ((4 : ℚ)^3 * (3/7))
  positivity

/-- Three identical empty tuples occupy zero input words. They still
require nine words in the allocator and the surviving ID must be two. -/
theorem zero_stride (s : Memory) (tail : Guest.Clean 273 s) (front back : Program) :
    let P := front ++ (program front.length ++ back)
    let rows := [nilRow,nilRow,nilRow]
    let a := state zeroBatch (zeroOld s) rows 273 front.length 13 0
    ∃ b z j, Execution P zeroBatch zeroProblem rows a b z j ∧
      z.mem 117 = 3 ∧ z.mem 41 = 1 ∧ z.mem 218 = 282 ∧ z.mem 113 = 282 ∧
      TrimRAM.readRows 0 z.mem = [nilRow] ∧ TabAllocate.origin 273 3 z.mem 0 = 2 ∧
      Guest.Clean 282 z.mem := by
  intro P rows a
  have r : ForestLoop.Ready zeroBatch (zeroOld s) 0 0 rows a :=
    ready (by decide) (by decide) (by decide) (by decide) (zeroTail tail) ..
  obtain ⟨b,z,j,e⟩ := placed r (D := zeroProblem) (zeroSaved s) (site program front back)
  have eq : cursor a = 273 := state_cursor ..
  have out := e.result
  rw [eq] at out
  change zeroProblem.Handoff 273 273 [nilRow,nilRow,nilRow] z.mem at out
  have pos : 0 < (zeroProblem.select [nilRow,nilRow,nilRow]).length := by rw [triples];decide
  obtain ⟨i,origin,_,last,_⟩ := out.value.source ⟨0,pos⟩
  have ge : 2 ≤ i.val := last ⟨2,by decide⟩ (Subsingleton.elim ..)
  have upper : i.val < 3 := i.isLt
  have hi : i.val = 2 := by omega
  exact ⟨b,z,j,e,out.controller.stored,out.count.trans (by rw [triples]; rfl),out.ptr,out.free,
    out.read.trans triples,origin.trans (by rw [hi]; rfl),out.tail⟩

def negativeProblem : Problem 2 1 :=
  ⟨293,298,⟨2,6,-3,24⟩,problem.X,problem.y,problem.A,problem.t,-1/8,
    ⟨problem.rep.pos,problem.rep.matrix,problem.rep.target,by decide,by norm_num⟩⟩

theorem negative_input (s : Memory) : Input negativeProblem 300 5 ((initial s).update 146 (-3)) := by
  have h := input s
  have r := h.bank
  refine ⟨⟨h.src.matrixHigh,h.src.targetHigh,h.src.matrixEnd,h.src.targetEnd,?_,?_⟩,
    ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j
    change ((initial s).update 146 (-3)) (293+i.val*1+j.val) = _
    rw [Finsupp.update_apply,ite_eq_right (by omega)]
    exact h.src.matrix i j
  · intro i
    change ((initial s).update 146 (-3)) (298+i.val) = _
    rw [Finsupp.update_apply,ite_eq_right (by omega)]
    exact h.src.target i
  all_goals simp [Finsupp.update_apply]
  exacts [r.ambient, r.stride, r.matrix, r.target, r.rank, r.scale, rfl, r.denominator, h.ptr, h.index]

/-- A negative numerator survives the save and restore, and a nonempty
raw table with an empty selected list still pays for both output arrays. -/
theorem negative (s : Memory) (tail : Guest.Clean 330 s) (front back : Program) :
    let P := front ++ (program front.length ++ back)
    let old := prepared ((initial s).update 146 (-3))
    let a := state eightBatch old TabSelect.Test.xs 330 front.length 0 1
    ∃ b z j, Execution P eightBatch negativeProblem TabSelect.Test.xs a b z j ∧
      b.mem 146 = -3 ∧ z.mem 41 = 0 ∧ TrimRAM.readRows 1 z.mem = [] ∧
      z.mem 218 = 362 ∧ z.mem 113 = 370 ∧ Guest.Clean 370 z.mem := by
  intro P old a
  have inp := negative_input s
  have clean : Guest.Clean 330 old := dirty_tail inp (by decide) (by
    intro q hq
    rw [Finsupp.update_apply,ite_eq_right (by omega)]
    exact initial_tail tail q hq)
  have r : ForestLoop.Ready eightBatch old 6 0 TabSelect.Test.xs a :=
    ready (by decide) (by decide) (by decide) (by decide) clean ..
  obtain ⟨b,z,j,e⟩ := placed r (D := negativeProblem) (init_exact inp).2.saved
    (site program front back)
  have cur : cursor a = 330 := state_cursor ..
  have out := e.result
  rw [cur] at out
  change negativeProblem.Handoff 308 330 TabSelect.Test.xs z.mem at out
  have none : negativeProblem.select TabSelect.Test.xs = [] := by
    rw [Problem.select,TabSelect.answer,← TabSelect.trim_distinct]
    apply CleanList.trim_negative
    rw [TableRows.margin_eq]
    change (2 : ℚ)^3 * (-1/8) < 0
    norm_num
  exact ⟨b,z,j,e,e.loaded.ports.durable.numerator,out.count.trans (by rw [none]; rfl),
    out.read.trans none,out.ptr,out.free,out.tail⟩

#print axioms empty
#print axioms zero_stride
#print axioms negative
end Test
end CVPRelease.AuxFinish
