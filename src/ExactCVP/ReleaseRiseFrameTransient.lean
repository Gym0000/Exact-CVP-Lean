import ExactCVP.ReleaseRiseFrameSelector

/-! # A worker which temporarily destroys both the anchor and a saved cell -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

namespace Boundary
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Algorithm (run_add)
open FullTile.Boundary (start clean)
variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

/-- A test worker can use 159 and even the saved height at 265 temporarily. -/
def damage : Ops :=
  [.const link (-8),.const ⟨20,by decide⟩ 265,.store ⟨20,by decide⟩ link,
   .const ⟨160,by decide⟩ (-1),.const ⟨163,by decide⟩ (-2),
   .const ⟨205,by decide⟩ (-3),.const ⟨217,by decide⟩ (-4)]

def repair : Ops :=
  [.const link 265,.const ⟨20,by decide⟩ 7,.store link ⟨20,by decide⟩,.const free (-12)]

def row : Ops :=
  [.const ⟨113,by decide⟩ 275,.const ⟨218,by decide⟩ 274,.const ⟨41,by decide⟩ 1,
   .const ⟨20,by decide⟩ (-13),.store ⟨218,by decide⟩ ⟨20,by decide⟩]

def body : Text := .seq (block damage) (.seq (block repair) (block row))
def slot : Slot := ScheduleRAM.code body
def heap : Finset ℕ := {20,159,160,163,164,205,217,265}
def tail : Finset ℕ := {20,41,113,218,274}
def limits : Window := ⟨258,275,9,by decide⟩
def signed : List (Coeff 1) := [fun _ => -13]

theorem broken (a : Memory) :
    Spill.Checked limits damage a (evalBlock damage a) heap ∧
    evalBlock damage a 159 = -8 ∧ evalBlock damage a 265 = -8 := by
  refine ⟨⟨?_,?_,rfl⟩,?_,?_⟩
  · simp [damage,link,safeBlock,safeOp,lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,limits]
    decide
  · simp [damage,link,writesIn,lower,writeAddress,heap,eval,Finsupp.update_apply]
  all_goals simp [damage,link,evalBlock,lower,eval,Finsupp.update_apply]

theorem repaired (u : Memory) :
    Spill.Checked limits repair u (evalBlock repair u) heap ∧
    evalBlock repair u 159 = 265 ∧ evalBlock repair u 265 = 7 := by
  refine ⟨⟨?_,?_,rfl⟩,?_,?_⟩
  · simp [repair,link,free,safeBlock,safeOp,lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,limits]
    decide
  · simp [repair,link,free,writesIn,lower,writeAddress,heap,eval,Finsupp.update_apply]
  all_goals simp [repair,link,free,evalBlock,lower,eval,Finsupp.update_apply]

theorem emitted (v : Memory) :
    Spill.Checked limits row v (evalBlock row v) tail ∧
    evalBlock row v 113 = 275 ∧ evalBlock row v 218 = 274 ∧
    evalBlock row v 41 = 1 ∧ evalBlock row v 274 = -13 := by
  refine ⟨⟨?_,?_,rfl⟩,?_,?_,?_,?_⟩
  · simp [row,safeBlock,safeOp,lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,limits]
    decide
  · simp [row,writesIn,lower,writeAddress,tail,eval,Finsupp.update_apply]
  all_goals simp [row,evalBlock,lower,eval,Finsupp.update_apply]

theorem example_path (h : Call 265 m a) (height : m 160 = 7) :
    ∃ b, Edge.ExactRun limits body a b 16 (heap ∪ tail) ∧ Kept 265 a b ∧
      Selected 265 275 274 signed b := by
  obtain ⟨p,_,_⟩ := broken a
  obtain ⟨r,ptr,saved⟩ := repaired (evalBlock damage a)
  obtain ⟨e,free,base,count,value⟩ := emitted (evalBlock repair (evalBlock damage a))
  have prefixPath := p.exactRun
  have full : Edge.ExactRun limits body a (evalBlock row (evalBlock repair (evalBlock damage a)))
      16 (heap ∪ tail) :=
    (prefixPath.enlarge Finset.subset_union_left).seq
      ((r.exactRun.enlarge Finset.subset_union_left).seq
        (e.exactRun.enlarge Finset.subset_union_right))
  have at265 : a 265 = 7 := (h.order 0 (by decide)).trans height
  refine ⟨_,full,⟨(e.frame 159 (by decide)).trans (ptr.trans h.anchor.symm),?_⟩,
    ⟨by decide,by decide,?_⟩,by decide,?_,free,base,count⟩
  · intro j lo hi
    by_cases hj : j = 265
    · subst j
      exact (e.frame _ (by decide)).trans (saved.trans at265.symm)
    · exact full.frame j (by simp [heap,tail]; omega)
  · intro i j
    have iz : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    have jz : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    change evalBlock row (evalBlock repair (evalBlock damage a)) (274+i.val*1+j.val) = signed.get i j
    rw [iz,jz]
    have eq : signed.get i j = -13 := by
      have same : i = ⟨0,by decide⟩ := Fin.ext iz
      rw [same]
      rfl
    exact value.trans eq.symm
  · intro j hj
    exact (full.frame j (by simp [heap,tail]; omega)).trans (h.clean j (by omega))

#print axioms damage
#print axioms repair
#print axioms row
#print axioms slot
#print axioms example_path

end Boundary


end CVPRelease.RiseFrame
