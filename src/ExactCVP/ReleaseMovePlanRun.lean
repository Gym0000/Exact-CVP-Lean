import ExactCVP.ReleaseMovePlan
import ExactCVP.ReleaseAdaptivePath

/-! # Closing the padding branch before a real movement request -/
namespace CVPRelease.MovePlan
open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib.Compose
open NetFront (resPtr modulus residueBlock multiplier)

variable {n H d p q r : ℕ} {W : Window} {x : NetTape.Tape n H}
    {s u v : Memory} {A : Spec.Basis d n}

theorem dispatch_run (l : Layout W p r q n H) (start : NetFront.Result p x s)
    (out : s 225 = (r:ℤ)) (mat : s 226 = (q:ℤ)) (A : Spec.Basis d n) :
    Runs W dispatch s (afterTicks n H+4) (changeWrites r q n)
      (fun z => Output A q z (NetTape.prepare A H x)) := by
  by_cases valid : NetFront.u x ≤ H ∧ NetFront.v x ≤ H
  · have ok := start.active_iff.mpr valid
    obtain ⟨z,k,steps,rate,answer,frame,pre⟩ := active_run l start out mat ok A
    have pos : 0 < s 220 := by omega
    have high : bits (s 220) ≤ (W.env 0).width := by
      rw [ok]; change 1 ≤ _
      simp only [Window.env]
      omega
    have path : Edge.ExactRun W active s z k (changeWrites r q n) := ⟨steps,frame,pre⟩
    have yes := KernelRAM.branch_on (r:=⟨220,by decide⟩) (b:=KernelRAM.reject)
      l.kernel.room pos high path
    exact ⟨z,_,yes.steps,by omega,answer,yes.frame,yes.writes⟩
  · have off := start.padding_iff.mpr (by omega)
    have no : ¬ 0 < s 220 := by omega
    have small : bits (s 220) ≤ (W.env 0).width := by rw [off]; exact Nat.zero_le _
    have wr : 227 ∈ changeWrites r q n :=
      Finset.mem_union_right _ (KernelRAM.mem_writes.mpr (by omega))
    have ctrl : ctl ∈ changeWrites r q n :=
      Finset.mem_union_right _ (Finset.mem_union_left _ KernelRAM.ctrl_scratch)
    have reset := KernelRAM.constant (s:=s) (E:=changeWrites r q n) 227 0 l.kernel.room wr
      (Nat.zero_le _)
    have negative := KernelRAM.branch_off (r:=⟨220,by decide⟩) (a:=active)
      l.kernel.room no small ctrl reset
    refine ⟨_,_,negative.steps,by omega,?_,negative.frame,negative.writes⟩
    rw [(start.padding_prepare A).mp off]
    simp [Output,Finsupp.update_apply,show ctl = 256 from rfl,off]

theorem runs (l : Layout W p r q n H) (start : Entry s p r q x) (A : Spec.Basis d n) :
    Runs W text s (ticks n H) (writes r q n) (fun z => Output A q z (NetTape.prepare A H x)) := by
  apply (NetFront.front_runs l.front start.toEntry).seq
  intro u fr stage
  exact dispatch_run l stage ((fr 225 (by rw [NetFront.mem_writes]; omega)).trans start.out)
    ((fr 226 (by rw [NetFront.mem_writes]; omega)).trans start.mat) A

def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem size : (lowered text).size = 296 := by decide +kernel

theorem ticks_le (n H : ℕ) :
    ticks n H ≤ 24*n*n + 22*n + 16*(n*(H+17)) + 85*H + 910 := by
  have := NetFront.budget_le H
  rw [ticks,afterTicks,ResidueRAM.budget,KernelRAM.ticks_eq]
  omega

theorem flag (A : Spec.Basis d n) (z : Memory) (plan : NetTape.Plan d n)
    (ans : Output A q z plan) :
    (z 227 = 1 ↔ ∃ c, plan = .ask c) ∧ (z 227 = 0 ↔ plan.query? = none) := by
  cases plan with
  | padding | rejected => simp [NetTape.Plan.query?,ans.2]
  | ask c => simp [NetTape.Plan.query?,ans.2.1]

theorem placed (A : Spec.Basis d n) {s : State} {P : Program} (l : Layout W p r q n H)
    (start : Entry s.mem p r q x) (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    let cap : Adaptive.Charge := ⟨ticks n H, W.unit (s.pc+296) * ticks n H⟩
    ∃ t cost, Adaptive.Move P (writes r q n) cap s t cost ∧ t.pc = s.pc+296 ∧
      Output A q t.mem (NetTape.prepare A H x) ∧
      (t.mem 227 = 0 ↔ (NetTape.prepare A H x).query? = none) ∧
      ∀ b ≥ cost.ticks, run P b s = run P (b-cost.ticks) t := by
  intro cap
  obtain ⟨t,c,path,pc,answer,_,_⟩ := Adaptive.move_of_runs (cap:=cap)
    (runs l start A) live here (L := s.pc+296) (by rw [size]) le_rfl le_rfl
  refine ⟨t,c,path,by rw [pc,size],answer,(flag A _ _ answer).2,?_⟩
  intro b enough
  conv_lhs => rw [← Nat.add_sub_of_le enough,LinftySVP.Algorithm.run_add,path.path.run_eq,PMF.pure_bind]

#print axioms program
#print axioms text
#print axioms runs
#print axioms placed
end CVPRelease.MovePlan
