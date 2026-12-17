import ExactCVP.ReleaseEndLeafBoundary
import ExactCVP.ReleaseEndLeafConsumer

/-! # Success, full cut, dirty zero output and a complete random call -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm (init)
namespace Boundary

def sample (f : ℕ → Bool) : Prepared 0 3 3 1 :=
  ⟨CenterBits.testBasis,by decide,fun _ => Exact.zero,Exact.integer 1,1,0,0,
    PickRow.Boundary.records,by decide,CenterBits.testKey,fun i => f i.val⟩

theorem sample_eq (f : ℕ → Bool) : (sample f).leaf = PickRow.Boundary.test f := by
  have tags {i j : ℕ} (e : i = j) :
      Scalar.reindex e (fun l => f l.val) = fun l => f l.val := by
    cases e
    rfl
  unfold PickRow.Prepared.leaf
  rw [show Scalar.reindex (sample f).length_eq.symm (sample f).tape =
    fun l => f l.val from tags _]
  let make := fun V : ℚ => (⟨CenterBits.testBasis, CenterBits.testKey, 0, by decide,
    fun _ => Exact.zero, V, 1, PickRow.Boundary.records, by decide,
    fun j => f j.val⟩ : PickRow.Leaf 0 3 3 1)
  have variance : (sample f).variance = Exact.integer 1 := by
    change Pick.qSq (Exact.integer 1) 1 0 = Exact.integer 1
    decide
  exact congrArg make variance

def later := sample PickRow.Boundary.later

theorem later_eq : later.leaf = PickRow.Boundary.test PickRow.Boundary.later := sample_eq _

/-- The ticket hits row two after one rejection. Its zero failure flag
must become one for MatVec. The two copied suffix words both survive. -/
theorem success (old : Memory) :
    let a := packed later
    let p := matrixBase later
    let dst := destBase later
    let P := host 0 text []
    ∃ m y z u v rev, Execution P (init m) y z u v later a p dst 1 2 rev ∧
      z.mem 215 = 2 ∧ z.mem 216 = 0 ∧ u.mem 215 = 1 ∧ u.mem 216 = 1 ∧
      v.mem (dst+1) = 3 ∧ v.mem (dst+2) = -1 ∧ Dirty later old m := by
  intro a p dst P
  obtain ⟨m,h,_,dirty⟩ := packed_input later old
  have small : later.leaf.Small 2 := by rw [later_eq]; exact PickRow.Boundary.small _
  have fields : PickRow.Chart later.leaf 1 := by rw [later_eq]; exact PickRow.Boundary.chart _
  obtain ⟨y,z,u,v,rev,e⟩ := placed (s := init m) (packed_layout later)
    (by change 0 < Exact.integer 1; decide) (by decide) small fields h rfl (host_at 0 text [])
  have status := PickRow.Boundary.later_report
  simp only [PickRow.Boundary.report,Prod.mk.injEq] at status
  have row := e.reader.result.index
  have bit := e.reader.result.flag
  rw [later_eq] at row bit
  have left : later.leaf.problem.y 0 = 3 := by
    rw [later_eq,PickRow.selected]
    exact status.2.2.2.1
  have right : later.leaf.problem.y 1 = -1 := by
    rw [later_eq,PickRow.selected]
    exact status.2.2.2.2.1
  have out := CenterRAM.coord_fields.mp e.result.words
  have eq : marked later =
      Shear.applyT later.M later.J (fun j => z.mem (a.vec+j.val)) :=
    (later.read_eq e.reader.result).symm
  rw [eq] at out
  have x : v.mem (dst+1) = 3 :=
    (out 1).trans ((e.reader.result.result.old 0).trans left)
  have w : v.mem (dst+2) = -1 :=
    (out 2).trans ((e.reader.result.result.old 1).trans right)
  exact ⟨m,y,z,u,v,rev,e,row.trans (congrArg Nat.cast status.2.1),
    bit.trans (congrArg Nat.cast status.2.2.1),e.args.factor,e.args.flag,x,w,dirty⟩

/-- A genuinely nonempty child whose sole record occupies zero words. -/
def full : Prepared 0 1 1 1 :=
  ⟨fun _ _ => Exact.integer 1,by decide,fun _ => Exact.zero,Exact.integer 1,
    1,0,0,[fun _ => 0],by decide,fun _ _ => 0,fun _ => true⟩

theorem full_cut (old : Memory) :
    let a := packed full
    let dst := destBase full
    let P := host 9 dispatch []
    ∃ m v ticks, Dirty full old m ∧
      let s := {init m with pc := 9}
      run P ticks s = PMF.pure v ∧ v.pc = 574 ∧ v.halted = false ∧
      v.mem dst = full.reader.read full.M full.tape 0 ∧
      PrefixIn dispatch m ticks (writes a dst 1 1) ∧ SameOutside (writes a dst 1 1) m v.mem := by
  intro a dst P
  obtain ⟨m,h,_,dirty⟩ := packed_input full old
  have small : full.leaf.Small 0 := fun _ j => Fin.elim0 j
  have rank : LinearIndependent ℚ full.A.col := by
    rw [linearIndependent_iff_gsLengthSq_pos]
    intro i
    rw [← Exact.lengthSq_eq]
    fin_cases i
    decide
  have hq : 0 < full.Q := by change 0 < Exact.integer 1; decide
  obtain ⟨_,_,_,_,v,rev,_,_,_,pay,out⟩ := dispatch_placed (s := {init m with pc := 9})
    (packed_layout full) hq (by decide) small (chart rank hq) h rfl (host_at 9 dispatch [])
  have value := out.all 0
  simp only [Fin.val_zero,Nat.add_zero] at value
  exact ⟨m,v,_,dirty,pay.returned,pay.pc,pay.live,value,pay.written,pay.frame⟩

/-- Untouched garbage outside a three-word destination. No caller tape,
matrix, vector, chart or table is supplied. -/
theorem empty_dirty (old : Memory) (tail : Program) :
    let P := host 23 dispatch tail
    ∃ s v, s.pc = 23 ∧ s.mem 700 = 9 ∧ s.mem 701 = -11 ∧ s.mem 702 = 4 ∧
      EmptyExecution P s v 700 3 ∧ run P 63 s = PMF.pure v ∧ v.pc = 588 ∧
      v.mem 700 = 0 ∧ v.mem 701 = 0 ∧ v.mem 702 = 0 ∧
      v.mem 699 = old 699 ∧ v.mem 703 = old 703 ∧
      (emptyLog 700 3).filterMap id =
        [Chunks.Access.write 702 0,Chunks.Access.write 701 0,Chunks.Access.write 700 0] := by
  intro P
  let data := ((old.update 700 9).update 701 (-11)).update 702 4
  let m := ((data.update 211 0).update 248 3).update 219 700
  let s := {init m with pc := 23}
  have initial : s.mem = m := rfl
  obtain ⟨v,e⟩ := empty_placed (s := s) (n := 3) (dst := 700) (by decide)
    (by simp [initial,m,Finsupp.update_apply]) (by simp [initial,m,Finsupp.update_apply])
    (by simp [initial,m]) rfl (host_at 23 dispatch tail)
  have all := CenterRAM.coord_fields.mp e.output
  have keep (j : ℕ) (hi : 256 < j) (away : j < 700 ∨ 703 ≤ j) : v.mem j = m j := by
    apply e.paid.frame
    rw [tailWrites,Finset.mem_union,regs,mem_rg,MatVec.mem_writes]
    omega
  refine ⟨s,v,rfl,?_,?_,?_,e,e.paid.returned,e.paid.pc,all 0,all 1,all 2,?_,?_,?_⟩
  · simp [initial,m,data,Finsupp.update_apply]
  · simp [initial,m,data,Finsupp.update_apply]
  · simp [initial,m,data,Finsupp.update_apply]
  · rw [keep 699 (by decide) (by decide)]
    simp [m,data,Finsupp.update_apply]
  · rw [keep 703 (by decide) (by decide)]
    simp [m,data,Finsupp.update_apply]
  · rw [empty_stores]
    rfl

theorem zero_dimension (old : Memory) :
    ∃ m v, EmptyExecution (host 0 dispatch []) (init m) v 258 0 ∧
      run (host 0 dispatch []) 18 (init m) = PMF.pure v ∧
      (∀ l, 256 < l → v.mem l = old l) ∧ (emptyLog 258 0).filterMap id = [] := by
  let m := ((old.update 211 0).update 248 0).update 219 258
  have initial : (init m).mem = m := rfl
  obtain ⟨v,e⟩ := empty_placed (s := init m) (n := 0) (dst := 258) (by decide)
    (by simp [initial,m,Finsupp.update_apply]) (by simp [initial,m,Finsupp.update_apply])
    (by simp [initial,m]) rfl (host_at 0 dispatch [])
  refine ⟨m,v,e,e.paid.returned,?_,by rw [empty_stores]; rfl⟩
  intro l hi
  have keep : v.mem l = (init m).mem l := e.paid.frame l (by
    rw [tailWrites,Finset.mem_union,regs,mem_rg,MatVec.mem_writes]
    omega)
  rw [keep,initial]
  simp [m,Finsupp.update_apply,show l ≠ 211 by omega,show l ≠ 248 by omega,show l ≠ 219 by omega]

end Boundary
end CVPRelease.EndLeaf
