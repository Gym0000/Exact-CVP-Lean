import ExactCVP.ReleaseGroupGateTestBase

/-! # Boundaries at the two different comparisons, including an absent stream -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)

namespace Test

def zeroDraw {m n : ℕ} (D : Data m n) : D.Draw := (0,0)

theorem singleton_total (v : ℕ) :
    (emptyDim 1 v).total (zeroDraw (emptyDim 1 v)) = 1+v+1 := by
  have len : (emptyDim 1 v).v = v := List.length_replicate
  rw [Data.total,len]
  rfl

theorem cap_zero (D : Data 0 0) : D.Q = 512 := by
  simp [Data.Q,Meter.limit]

/-- Exactly 512 fixed units. The one emitted occurrence is built.
The bill for the remaining 510 tasks is strictly positive. -/
theorem equality (s : State) :
    let D := emptyDim 1 510
    let a := zeroDraw D
    ∃ z k, run host k (start D s) = PMF.pure z ∧ z.pc = 787 ∧ z.halted = false ∧
      z.mem 254 = 1 ∧ z.mem 255 = 0 ∧ z.mem 251 = 0 ∧ z.mem 22 = 1 ∧
      D.Built a z.mem ∧ readIDs z.mem = [(0,0)] ∧
      D.tasks a = 510 ∧ remaining D z.mem (D.tasks a) = false := by
  let D := emptyDim 1 510
  let a := zeroDraw D
  obtain ⟨z,k,det,d⟩ := one_run (empty_input s (by decide : 0 < 1) 510) rfl rfl embedded a
  have edge : D.total a = D.Q := (singleton_total 510).trans (cap_zero D).symm
  have ok : D.Pass a := edge.le
  have o := d.output
  obtain ⟨pass,bal,next⟩ := o.at_limit edge
  have bill : D.tasks a = 510 := by
    have len : D.v = 510 := List.length_replicate
    rw [Data.tasks,len]
    rw [show CVP.Parameters.block 0 = 0 by decide,pow_zero]
    change TileRows.tasks (emptyDim 1 510).C (emptyDim 1 510).shift 510 1 [(0,0)] = 510
    decide
  refine ⟨z,k,det,d.pc,d.live,(o.required pass).1,pass,bal,(o.handoff ok).count,
    o.built ok,?_,bill,?_⟩
  · rw [o.read,ite_eq_left ok]; rfl
  · exact Bool.eq_false_iff.mpr (fun h => (show 510 ≠ 0 by decide) (bill.symm.trans ((next _).mp h)))

/-- One more other-list row. There is a valid stream at the gate, but
no builder call, even for this deterministic draw. -/
theorem over_by_one (s : State) :
    let D := emptyDim 1 511
    ∃ z k, run host k (start D s) = PMF.pure z ∧ z.pc = 787 ∧ z.halted = false ∧
      z.mem 215 = 1 ∧ z.mem 255 = 1 ∧ z.mem 251 = -1 ∧ readIDs z.mem = [] ∧
      ∃ y i j, k = i+j ∧ y.mem 215 = 1 ∧ y.mem 214 = 1 ∧
        run host j y = PMF.pure z ∧ j ≤ 16 ∧ BudgetGate.AccessBelow host y j 257 ∧
        ∀ p, 256 < p → z.mem p = y.mem p := by
  let D := emptyDim 1 511
  let a := zeroDraw D
  obtain ⟨z,k,det,d⟩ := one_run (empty_input s (by decide : 0 < 1) 511) rfl rfl embedded a
  have total : D.total a = 513 := singleton_total 511
  have excess : D.Q < D.total a := by rw [total, cap_zero]; exact show 512 < 513 by decide
  have bad := d.output.decision.2.1.mpr excess
  obtain ⟨y,i,j,eq,b,x⟩ := d.via
  have fit : D.K a ≤ D.Q := by rw [cap_zero]; exact show 1 ≤ 512 by decide
  have head : y.mem 215 = 1 := (b.output.result.accept fit).1
  obtain ⟨budget,access,frame⟩ := x.reject_word bad
  refine ⟨z,k,det,d.pc,d.live,(x.rejected (not_le.mpr excess)).2.2.2.2.2.2.2.2.trans head,bad,?_,?_,
    y,i,j,eq,head,b.output.result.count,x.result,budget,access,frame⟩
  · rw [d.output.balance,total,cap_zero]; rfl
  · rw [d.output.read,ite_eq_right (not_le.mpr excess)]

/-- K = 529 > 512 on this supported draw. No output ID cell is
initialized by either phase. All old high words from the base onward
survive, and even the gate's intermediate reads stay in the bank. -/
theorem overflow (s : State) :
    let D := emptyDim 23 0
    let a := zeroDraw D
    ∃ μ, Joint D host (start D s) μ ∧ ∃ r ∈ μ.support, r.value = a ∧
      r.state.mem 254 = 0 ∧ r.state.mem 255 = 1 ∧ r.state.mem 252 = 529 ∧
      (∀ p ≥ D.base, r.state.mem p = s.mem p) ∧
      ∃ y i j, r.ticks = i+j ∧ D.Paid host (start D s) a y i ∧
        y.mem 215 = 0 ∧ run host j y = PMF.pure r.state ∧
        BudgetGate.AccessBelow host y j 257 := by
  let D := emptyDim 23 0
  let a := zeroDraw D
  have h := empty_input s (by decide : 0 < 23) 0
  obtain ⟨μ,c⟩ := joint h rfl embedded
  obtain ⟨r,hr,eq,d⟩ := c.realize a
  have cnt : D.K a = 529 := all_pairs (u := 23) (0 : Coeff 0) (r := BucketDraw.k D.u) 0
  have no : ¬ D.K a ≤ D.Q := by rw [cnt,cap_zero]; exact show ¬529 ≤ 512 by decide
  have fail : ¬ D.Pass a := mt (D.fits a) no
  have off := d.output.emit.trans (ite_eq_right no)
  have bad := d.output.reject.trans (ite_eq_right fail)
  obtain ⟨y,i,j,e,b,x⟩ := d.via
  have absent := b.output.result.flag.trans (ite_eq_right no)
  have old := (b.rejection absent).2.2.2.2.2
  rw [b.output.base] at old
  obtain ⟨_,access,frame⟩ := x.reject_word bad
  refine ⟨μ,c,r,hr,eq,off,bad,?_,?_,y,i,j,e,b,absent,x.result,access⟩
  · rw [d.output.count,cnt]; rfl
  · intro p hp
    have high : 256 < p := lt_of_lt_of_le ((show 256 < D.p from show 256 < 258 by decide).trans D.past) hp
    exact (frame p high).trans ((old p hp).trans (install_high D s.mem p high))

end Test

#print axioms Test.singleton_total
#print axioms Test.cap_zero
#print axioms Test.equality
#print axioms Test.over_by_one
#print axioms Test.overflow

end CVPRelease.GroupGate
