import ExactCVP.ReleaseGroupResident
import ExactCVP.ReleaseGroupPorts

/-! # A concrete gate at which the only outstanding call is one rectangle -/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State Memory WellFormed)
open GroupGate (Data Layout)
open GroupState (Store Room)
open GroupEngine (Budget)
open Spec (Basis Coeff)
open FlagImage (Local)
open OnlineLimit (debit preparation)

variable {m n : ℕ}

def admit (endPC pc : ℕ) := gate endPC pc ++ GroupClear.linkCode (pc+828)
theorem admit_length (endPC pc : ℕ) : (admit endPC pc).length = 884 := by
  rw [admit,List.length_append,gate_length,GroupClear.link_length]

def allowance (D : Data m n) (b : Budget) (pc endPC w : ℕ) :=
  unit D b pc endPC w + GroupClear.limit D b (pc+828)

structure Forward (D : Data m n) (a : D.Draw) (z q : State)
    (f c : ℕ) (d : Coeff n) (bill : ℕ) : Prop where
  pc : q.pc = z.pc+884
  balance : q.mem 135 = ((c-bill:ℕ):ℤ)
  other : q.mem 134 = (D.v:ℤ)
  zero : ∀ i ∈ GroupClear.vacant, q.mem i = 0
  keep : ∀ i, 165 ≤ i → i ≤ 188 → q.mem i = z.mem i
  prior : ∀ i, 256 < i → i < f → q.mem i = z.mem i
  data : ∀ hy : 0 < D.v,
    let ps := Twice.selectPairs (raw D a) d
    ∃ hp : 0 < ps.length, ∃ X : RecoverRows.Arrays n
        (Twice.keepRows (D.C.midRow D.shift) ps).length (Twice.keepRows D.C.diffRow ps).length D.u,
      RectSetup.Raw (plan D a f d) D.C X (RectSetup.rectangle D.C D.shift ps D.ys hp hy)
        D.shift q.mem

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {s z y v q : State} {P : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i g k w pc endPC bill : ℕ} {ds : List (Coeff n)} {d : Coeff n}

theorem fields (h : Store D a P s A t b step ds c x z.mem j f)
    (chk : Checked D a h.accepted P z v j f c d bill) (ok : bill ≤ c)
    (safe : GroupClear.Safe v.mem q.mem) :
    q.mem 135 = ((c-bill:ℕ):ℤ) ∧ q.mem 134 = (D.v:ℤ) := by
  obtain ⟨y,k,ret,g⟩ := chk.trace
  have credit := g.credit
  rw [Debit.remaining,ite_eq_left ok] at credit
  exact ⟨(safe.keep _ (by decide)).trans credit,(safe.keep 134 (by decide)).trans
    ((g.frame _ (by rw [Debit.mem_footprint];decide)).trans
      ((ret.visit.saved.caller _ (by decide) (by decide)).trans h.bank.otherCount))⟩

theorem forward (r : Room D b step) (cover : cells D ≤ step)
    (l : Layout D) (hi : RectSetup.High (D.src a))
    (eq : D.C = Twice.prepare A t t₁ t₂) (bd : LabelMaterial.Bounds w D.C D.xs.get D.shift)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f) (hy : 0 < D.v)
    (ok : debit A t t₁ t₂ D.c D.shift D.v (raw D a) d ≤ c)
    (live : z.halted = false) (site : Guest.Placed P z.pc (admit endPC z.pc)) :
    ∃ q, Local P z q (preparation (raw D a) (allowance D b z.pc endPC w) d) ∧
      Forward D a z q f c d (debit A t t₁ t₂ D.c D.shift D.v (raw D a) d) := by
  unfold admit at site
  have enter := Compile.placed_left site
  unfold gate at enter
  obtain ⟨v,inspectRun,chk⟩ := inspect r l eq bd h live (Compile.placed_left enter)
  have loc := chk.pc
  rw [ite_eq_left ok] at loc
  have right := Compile.placed_right site
  rw [gate_length,← loc] at right
  obtain ⟨hp,X,data⟩ := ready l r hi h chk hy
  obtain ⟨q,connect,pc,safe,rawAt⟩ := GroupClear.link_run data inspectRun.live right
  obtain ⟨balance,other⟩ := fields h chk ok safe
  rw [loc] at pc connect
  have step := inspectRun.join connect
  refine ⟨q,?_,pc,balance,other,safe.zero,?_,?_,fun _ => ⟨hp,X,rawAt⟩⟩
  · have hv : D.v ≤ D.Q := Nat.le_of_add_left_le (Nat.le_of_add_right_le h.accepted)
    have cost := D.fits a h.accepted
    have small := GroupClear.upper (p:=plan D a f d) D b (z.pc+828)
      ((GroupCredit.count_le (D.C.midRow D.shift) (raw D a) d).trans cost)
      ((GroupCredit.count_le D.C.diffRow (raw D a) d).trans cost)
      hv ((end_eq ..).le.trans (enough h r cover))
    have le : preparation (raw D a) (inspectPrice D b z.pc w) d +
        (RectPorts.fee (plan D a f d) n
          (Twice.keepRows (D.C.midRow D.shift) (Twice.selectPairs (raw D a) d)).length
          (Twice.keepRows D.C.diffRow (Twice.selectPairs (raw D a) d)).length
          D.v m (z.pc+828) + GroupClear.fee) ≤
        preparation (raw D a) (allowance D b z.pc endPC w) d := by
      rw [preparation,preparation,allowance,unit,Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add (Nat.le_add_right ..)
        (small.trans (Nat.le_mul_of_pos_left _ (by omega)))
    obtain ⟨k,lim,path⟩ := step.run
    exact ⟨⟨k,lim.trans le,path⟩,step.time.trans (Nat.add_le_add_left le _),step.live⟩
  · exact fun i lo hi => (safe.keep i (by omega)).trans (chk.save i (by omega) (by omega))
  · exact fun i lo hi => (safe.keep i (by omega)).trans (chk.prior i lo hi)

#print axioms admit
#print axioms fields
#print axioms forward
end CVPRelease.GroupVisit
