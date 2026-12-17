import ExactCVP.ReleaseGroupGateSetup

/-! # Exact jump paths at arbitrary placement -/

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

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm (run_one step_const constState)
open RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

variable {P : Program} {t : State} {w j : ℕ} {F : Finset ℕ}

theorem branch_parts (h : At P t.pc (fragment ctl (lowered branch) t.pc)) :
    P[t.pc]? = some (.jmpPos 250 (t.pc+4)) ∧
    P[t.pc+1]? = some (.const 255 1) ∧
    P[t.pc+2]? = some (.const 256 1) ∧
    P[t.pc+3]? = some (.jmpPos 256 (t.pc+434)) ∧
    At P (t.pc+4) (fragment ctl (lowered acceptedText) (t.pc+4)) := by
  obtain ⟨head,no,back,yes⟩ := Returning.if_parts h
  exact ⟨head,no 0 (show 0 < 1 by decide),back 0 (by simp),back 1 (by simp),yes⟩

private theorem jump {x target : ℕ} (fetch : P[t.pc]? = some (.jmpPos x target)) :
    WritePrefix P t 1 F := by
  intro i hi y hy _ op read k wr
  obtain rfl := Nat.lt_one_iff.mp hi
  obtain rfl : y = t := (PMF.mem_support_pure_iff ..).mp hy
  obtain rfl := Option.some.inj (read.symm.trans fetch)
  cases wr

private theorem put {x : ℕ} (fetch : P[t.pc]? = some (.const x 1)) (hx : x ∈ F) :
    WritePrefix P t 1 F := by
  intro i hi y hy _ op read k wr
  obtain rfl := Nat.lt_one_iff.mp hi
  obtain rfl : y = t := (PMF.mem_support_pure_iff ..).mp hy
  obtain rfl := Option.some.inj (read.symm.trans fetch)
  exact (Option.some.inj wr) ▸ hx

/-- On a rejected path only the reject flag and control are assigned. -/
def rejectRegs : Finset ℕ := {255,256}

theorem reject_exact (l : Layout D) (d : Guarded D a s) (fail : ¬D.Pass a) (w : ℕ) :
    ExactRun (D.window a w) branch s ((s.update 255 1).update 256 1) 4 rejectRegs := by
  have zero := d.bit.trans (ite_eq_right fail)
  have hi := l.bank a w
  have one : bits 1 ≤ ((D.window a w).env 0).width := address_word (i := 1) (by omega)
  constructor
  · have no : Steps (D.window a w) (.atom (.const r[255] 1)) s (s.update 255 1) 1 := by
      apply Steps.atom
      · simp [Named.Op.lower]
      · simp [Named.Op.lower,safeOp,instruction,memoryAddresses,operands,one]
        omega
    exact Steps.ifFalse (r := r[250]) (by change ¬0 < s 250; omega) hi
      (by change bits (s 250) ≤ _; rw [zero]; exact Nat.zero_le _) no
  · exact ((SameOutside.refl rejectRegs s).update (by decide : 255 ∈ rejectRegs) 1).update
      (by decide : 256 ∈ rejectRegs) 1
  · intro P t hm live place
    obtain ⟨head,flag,ctrl,back,_⟩ := branch_parts place
    let x := testState 250 (t.pc+4) t
    have pc : x.pc = t.pc+1 := by simp [x,LinftySVP.Algorithm.Structured.testState_pc,hm,zero]
    have set : P[x.pc]? = some (.const 255 1) := pc.symm ▸ flag
    let y := constState x 255 1
    have ctlAt : P[y.pc]? = some (.const 256 1) := by
      change P[x.pc+1]? = _
      rw [pc]
      exact ctrl
    have jumpAt : P[(constState y 256 1).pc]? = some (.jmpPos 256 (t.pc+434)) := by
      change P[x.pc+1+1]? = _
      rw [pc]
      exact back
    exact writePrefix_append (test_run live head) (jump head)
      (writePrefix_append ((run_one P x).trans (step_const P x 255 1 rfl set)) (put set (by decide))
        (writePrefix_append ((run_one P y).trans (step_const P y 256 1 rfl ctlAt))
          (put ctlAt (by decide)) (jump jumpAt)))

theorem accept_exact (l : Layout D) (d : Guarded D a s) (ok : D.Pass a)
    (path : ExactRun (D.window a w) acceptedText s z j F) :
    ExactRun (D.window a w) branch s z (1+j) F := by
  have on := d.bit.trans (ite_eq_left ok)
  have hi := l.bank a w
  refine ⟨Steps.ifTrue (r := r[250]) (by change 0 < s 250; omega) hi
    (by change bits (s 250) ≤ _; rw [on]; exact address_word (i := 1) (by omega))
    path.steps, path.frame, ?_⟩
  intro P t hm live place
  obtain ⟨head,_,_,_,body⟩ := branch_parts place
  let x := testState 250 (t.pc+4) t
  have pc : x.pc = t.pc+4 := by simp [x,LinftySVP.Algorithm.Structured.testState_pc,hm,on]
  exact writePrefix_append (test_run live head) (jump head) (path.writes P x hm rfl (pc ▸ body))

#print axioms branch_parts
#print axioms jump
#print axioms put
#print axioms reject_exact
#print axioms accept_exact

end CVPRelease.GroupGate
