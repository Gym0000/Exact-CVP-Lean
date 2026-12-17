import ExactCVP.ReleaseRootReturnLinked

/-! # Boundary case with a real back edge and an empty return on every visit -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)
open ForestLoop (Batch Ready AtPC cursor)
open CVPRelease.Flow (Exit)

open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open scoped RSA.Machine.Primitives

theorem Data.empty (D : Data m n) : D.out [] = [] ∧ D.answer [] = 0 := by
  have eq : D.out [] = [] := by
    rw [Data.out,DirectPick.output,← CleanList.program_eq]
    rfl
  refine ⟨eq,?_⟩
  rw [Data.answer,← DirectPick.choose_output]
  change CleanList.choose D.A D.t (D.out []) = _
  rw [eq,CleanList.choose_nil]

namespace Test

/-- The test body poisons a source dimension, a width and the incoming
correction register. It spends no high memory and emits no rows. -/
def emptyOps : Ops := [.const r[20] 0, .const r[161] 0, .const r[172] (-3),
  .const r[126] (-19), .const r[20] 1, .sub r[119] r[119] r[20]]

def emptyBody (pc : ℕ) := ScheduleRAM.code (block emptyOps) pc
def emptyWrites : Finset ℕ := {20,119,126,161,172}
def emptyFee (t : Batch) := (ScheduleRAM.budget 6 t.count.size).time

variable {t : Batch} {v : Memory} {left pc : ℕ} {P : Program} {s : State}
    {xs : List t.Row}

theorem decrement (h : Ready t v 0 (left+1) xs s)
    (loc : Guest.Placed P s.pc (emptyBody s.pc)) :
    ∃ z, ScheduleRAM.Return P emptyOps t.count.size 6 emptyWrites s z ∧
      z.mem 119 = (left:ℤ) ∧ z.mem 126 = -19 ∧ z.mem 172 = -3 ∧ z.mem 161 = 0 := by
  let W := ScheduleRAM.window t.count.size
  have width := ScheduleRAM.wide (Nat.size_le_size h.count)
  have rem : bits (s.mem 119) ≤ (W.env 0).width := by rw [h.control.remaining]; exact width
  have c : 5 ≤ (W.env 0).width := by unfold W; rw [ScheduleRAM.operand_width]; omega
  have small : bits 3 ≤ (W.env 0).width := (by decide : bits 3 ≤ 5).trans c
  have big : bits 19 ≤ (W.env 0).width := (by decide : bits 19 ≤ 5).trans c
  have one : 1 ≤ (W.env 0).width := by omega
  have safe : safeBlock W emptyOps s.mem := by
    simp [emptyOps,safeBlock,safeOp,lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,rem,small,big,one]
    simp [W,ScheduleRAM.window]
  have wr : writesIn emptyWrites emptyOps s.mem := by
    simp [emptyOps,emptyWrites,writesIn,lower,writeAddress]
  have ok : ScheduleRAM.Checked t.count.size emptyOps s.mem (evalBlock emptyOps s.mem)
      emptyWrites := ⟨safe,wr,rfl⟩
  obtain ⟨z,r,mem⟩ := ok.placed (n:=6) rfl rfl (by decide) rfl h.live loc
  exact ⟨z,r,by simp [mem,emptyOps,evalBlock,lower,eval,Finsupp.update_apply,h.control.remaining]⟩

theorem emptySingle (P : Program) (t : Batch) (v : Memory) (pc : ℕ) :
    ForestLoop.Single P t v 0 (emptyFee t) pc emptyBody (PMF.pure []) := by
  intro left xs s entry loc
  have h := entry.2
  obtain ⟨z,r,rem,_,_,_⟩ := decrement h (by rw [entry.1]; exact loc)
  have runZ : Local P s z (emptyFee t) :=
    ⟨⟨6,Nat.le_mul_of_pos_left _ (by omega),r.run_eq⟩,r.paid,r.live⟩
  refine FlagImage.Stage.point runZ [] ⟨?_,?_⟩
  · rw [r.next,entry.1]
    rfl
  have unchanged (i : ℕ) (lo : 100 ≤ i) (hi : i < 119) :=
    r.frame i (by simp [emptyWrites]; omega)
  have above (i : ℕ) (lo : 256 < i) := r.frame i (by simp [emptyWrites]; omega)
  have same : cursor z = cursor s := by rw [cursor,cursor,unchanged 113 (by decide) (by decide)]
  have ctl := h.control
  constructor
  · exact r.live
  · rw [same]
    have regs := h.header
    cases regs
    constructor <;> apply Eq.trans (unchanged _ (by decide) (by decide)) <;> assumption
  · rw [List.append_nil]
    refine ⟨ctl.high,(unchanged _ (by decide) (by decide)).trans ctl.stored,
      (unchanged _ (by decide) (by decide)).trans ctl.ptr,rem,?_⟩
    intro i
    exact (above _ (ctl.high.trans_le (Nat.le_add_right ..))).trans (ctl.words i)
  · exact ⟨fun i lo hi => r.frame i (by simp [emptyWrites]; omega),fun i lo _ => above i lo⟩
  · rw [same]
    intro i hi
    have := h.positive
    exact (above i (by omega)).trans (h.clean i hi)
  · exact Nat.zero_le _
  · exact same.ge
  · exact same.le

theorem nil_law (α : Type) (k : ℕ) :
    (GDD.Prob.iidList (PMF.pure ([] : List α)) k).map List.flatten = PMF.pure [] := by
  induction k with
  | zero => rw [GDD.Prob.iidList_zero,PMF.pure_map]; rfl
  | succ j ih =>
    rw [GDD.Prob.iidList_succ,PMF.pure_bind,PMF.map_comp]
    exact ih

#print axioms emptyBody
#print axioms emptySingle
#print axioms nil_law

end Test
end CVPRelease.RootReturn
