import ExactCVP.ReleaseEndLeafPacked
import ExactCVP.ReleaseEndLeafLevel

/-! # Executable checks and physical boundary cases -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm (init)

namespace Boundary

/-- Unit scaled variance and a nontrivial three-row reader. Its all-ones
tape forces both the categorical and the scalar fallbacks. -/
def exhausted : Prepared 0 3 3 1 :=
  ⟨CenterBits.testBasis,by decide,fun _ => Exact.zero,Exact.integer 1,1,0,0,
    PickRow.Boundary.records,by decide,CenterBits.testKey,fun _ => true⟩

theorem exhausted_eq : exhausted.leaf = PickRow.Boundary.test PickRow.Boundary.timeout := by
  rfl

theorem exhausted_fields : PickRow.Chart exhausted.leaf 1 ∧ exhausted.leaf.Small 2 := by
  rw [exhausted_eq]
  exact ⟨PickRow.Boundary.chart _,PickRow.Boundary.small _⟩

/-- All three returned integers, including the negative middle word. -/
theorem exhausted_read {m : Memory} {a : Bases} (read : PickRow.Joined exhausted.leaf a 1 2 m) :
    vw (marked exhausted) = [3,-3,1] := by
  have raw : exhausted.leaf.problem.answer = ![3,-3,1] := by
    rw [exhausted_eq,ReverseRAM.Problem.answer,PickRow.Boundary.drawn,PickRow.Boundary.chosen]
    funext i
    fin_cases i <;> decide
  rw [← image_eq read,← Shear.applyT_eq,raw]
  decide

/-- This padding is only a test harness. The same live host may have
any list of instructions after the fragment, including a consumer. -/
def host (pc : ℕ) (body : Text) (tail : Program) : Program :=
  shortHost pc (fragment ctl (lowered body) pc) ++ tail

theorem host_at (pc : ℕ) (body : Text) (tail : Program) :
    At (host pc body tail) pc (fragment ctl (lowered body) pc) := by
  intro i hi
  have lt : pc+i < (shortHost pc (fragment ctl (lowered body) pc)).length := by
    simp only [shortHost,List.length_append,List.length_replicate]
    omega
  rw [host,List.getElem?_append_left lt]
  exact short_at _ _ _ hi

/-- An actual execution at PC 37 with stale destinations, arbitrary
incoming counters, and a trailing caller. The adapter must overwrite
the row number, while treating a ticket timeout as usable input. -/
theorem fallback (old : Memory) (clock peak : ℕ) (tail : Program) :
    let a := packed exhausted
    let p := matrixBase exhausted
    let dst := destBase exhausted
    let P := host 37 text tail
    ∃ m, Dirty exhausted old m ∧
      let s := {init m with pc := 37, time := clock, peak := peak}
      ∃ y z u v rev, Execution P s y z u v exhausted a p dst 1 2 rev ∧
        z.mem 215 = 0 ∧ z.mem 216 = 1 ∧ z.mem 253 = 304 ∧
        u.mem 215 = 1 ∧ u.mem 216 = 1 ∧
        WordsAt v.mem dst [3,-3,1] ∧ v.pc = 561 ∧
        run P (426+rev+(7+143)) s = PMF.pure v ∧
        ∀ more, run P (426+rev+(7+143)+more) s = run P more v := by
  intro a p dst P
  obtain ⟨m,h,_,dirty⟩ := packed_input exhausted old
  refine ⟨m,dirty,?_⟩
  intro s
  obtain ⟨y,z,u,v,rev,e⟩ := placed (s := s) (packed_layout exhausted)
    (by change 0 < Exact.integer 1; decide) (by decide) exhausted_fields.2 exhausted_fields.1
    h rfl (host_at 37 text tail)
  have read := e.reader.result
  have status := PickRow.Boundary.timeout_report
  simp only [PickRow.Boundary.report,Prod.mk.injEq] at status
  have ptr := read.cursor
  rw [show (packed exhausted).src = 280 from rfl,exhausted_eq,PickRow.Boundary.first_eq] at ptr
  have row := read.index
  have bit := read.flag
  rw [exhausted_eq] at row bit
  have row' : z.mem 215 = 0 := row.trans (congrArg Nat.cast status.2.1)
  have bit' : z.mem 216 = 1 := bit.trans (congrArg Nat.cast status.2.2.1)
  have words := e.result.words
  rw [exhausted_read read] at words
  have ticks : fuel exhausted rev = 426+rev+(7+143) := by
    rw [fuel,exhausted_eq]
    erw [status.1]
    rfl
  refine ⟨y,z,u,v,rev,e,row',bit',ptr,e.args.factor,e.args.flag,words,e.paid.pc,?_⟩
  rw [← ticks]
  exact ⟨e.paid.returned,e.paid.resume⟩

/-- A zero cut with a doubled first coordinate and a binary cross term.
The last coefficient is negative and contributes to the first output. -/
def key : Maps (15*1) 1 := fun i _ => if i.val = 0 then 1 else 0

def signed : Fin (15*1+1) → ℤ := fun i =>
  if i.val = 0 then 2 else if i.val = 15 then -3 else 0

def cross : Prepared 1 1 16 0 :=
  ⟨(fun i j => if i.val = j.val then Exact.integer 1 else Exact.zero),
    Nat.zero_le _,fun _ => Exact.zero,Exact.integer 1,1,0,1,[signed],by decide,key,fun _ => false⟩

theorem cross_values :
    Shear.T key 1 0 0 = 2 ∧ Shear.T key 1 0 15 = 1 ∧
    Shear.applyT key 1 signed 0 = 1 ∧ Shear.applyT key 1 signed 15 = -3 := by decide

theorem cross_raw : cross.leaf.problem.answer = signed := by
  have eq : cross.leaf.problem.y = signed := by
    rw [PickRow.Leaf.suffix_eq]
    have idx : cross.leaf.batch.index = ⟨0,cross.pos⟩ := by
      apply Fin.ext
      have lt : cross.leaf.batch.index.val < 1 := cross.leaf.batch.index.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    rw [idx]
    rfl
  rw [ReverseRAM.Problem.answer,eq]
  funext i
  rw [ChartBasis.concat_of_le _ _ i (Nat.zero_le _)]
  rfl

/-- The all-coordinate result of nonidentity T, with no reverse draws.
The initial contents of the result array and temporary vector are arbitrary. -/
theorem cross_block (old : Memory) :
    let a := packed cross
    let p := matrixBase cross
    let dst := destBase cross
    ∃ m, Dirty cross old m ∧
      Runs (window cross a p dst 0 2) text m (cap cross a p dst 0 0 2).ticks
        (writes a dst 16 0) (fun v => Output cross a p dst 0 2 v ∧
          v a.vec = 2 ∧ v (a.vec+15) = -3 ∧ v dst = 1 ∧ v (dst+15) = -3) := by
  intro a p dst
  obtain ⟨m,h,_,dirty⟩ := packed_input cross old
  have fields : PickRow.Chart cross.leaf 0 := by
    constructor <;> intro i <;> exact Fin.elim0 i
  have small : cross.leaf.Small 2 := by
    change ∀ i : Fin 1, ∀ j : Fin 16, (([signed].get i) j).natAbs.size ≤ 2
    intro i j
    fin_cases i
    change (signed j).natAbs.size ≤ 2
    unfold signed
    split_ifs <;> decide
  obtain ⟨y,z,u,v,rev,e⟩ := placed (s := init m) (packed_layout cross)
    (by change 0 < Exact.integer 1; decide) (by decide) small fields h rfl (At.self _)
  have raw := CenterRAM.coord_fields.mp e.result.vector
  rw [cross_raw] at raw
  have out := CenterRAM.coord_fields.mp e.result.words
  rw [← image_eq e.reader.result,← Shear.applyT_eq,cross_raw] at out
  have first := (out 0).trans cross_values.2.2.1
  have last := (out 15).trans cross_values.2.2.2
  simp only [Fin.val_zero,Nat.add_zero] at first
  refine ⟨m,dirty,e.paid.toReturn.runs e.paid.count ?_⟩
  exact ⟨e.result,raw 0,raw 15,first,last⟩

end Boundary
end CVPRelease.EndLeaf
