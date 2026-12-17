import ExactCVP.ReleaseGroupInspect

/-! # An unaffordable group really clears the earlier winner and returns -/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State Memory WellFormed)
open GroupGate (Data Layout)
open GroupState (Store Room Result AtPC)
open GroupEngine (Budget)
open Spec (Basis Coeff)
open FlagImage (Local)
open OnlineLimit (debit preparation)

variable {m n : ℕ}

def gate (endPC pc : ℕ) := program pc ++ GroupAbort.later endPC (pc+822)

theorem gate_length (endPC pc : ℕ) : (gate endPC pc).length = 828 := by
  rw [gate,List.length_append,length,GroupAbort.later_length]

def unit (D : Data m n) (b : Budget) (pc endPC w : ℕ) :=
  inspectPrice D b pc w + GroupAbort.latePrice (D.p+b.growth).size endPC

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {s z y v : State} {u : Memory} {P : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i g k w pc endPC bill : ℕ} {ds : List (Coeff n)} {d : Coeff n}

theorem enough (h : Store D a P s A t b step (d::ds) c x u j f)
    (r : Room D b step) (cover : cells D ≤ step) :
    fresh D a d f ≤ D.p+b.growth := by
  have cap := h.offset
  rw [List.length_cons] at cap
  have bound : j+1 ≤ D.Q := by have := GroupState.count h.accepted;omega
  have le := Nat.mul_le_mul_right step bound
  rw [Nat.add_mul,one_mul] at le
  have := h.cap
  have := (next h.accepted d f).2
  have := r.good a h.accepted
  omega

theorem reject (r : Room D b step) (cover : cells D ≤ step)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f)
    (chk : Checked D a h.accepted P z v j f c d bill) (bad : c < bill)
    (live : v.halted = false) (site : Guest.Placed P (z.pc+822) (GroupAbort.later endPC (z.pc+822))) :
    ∃ y, Local P v y (GroupAbort.latePrice (D.p+b.growth).size endPC) ∧
      Result D s endPC b none y := by
  have low := h.free.trans (next h.accepted d f).1
  have high := r.high
  have bound := enough h r cover
  have pos : 0 < fresh D a d f := by omega
  have loc := chk.pc
  rw [ite_eq_right (not_le.mpr bad)] at loc
  rw [← loc] at site
  obtain ⟨y,step,e⟩ := GroupAbort.late chk.free pos (Nat.size_le_size bound) live site
  have prior (i : ℕ) (hi : 256 < i) (lt : i < D.p) : y.mem i = z.mem i :=
    (e.frame i (by omega)).trans (chk.prior _ hi (lt.trans_le h.free))
  refine ⟨y,step,⟨e.pc,step.live,?_,_,e.free,low,bound,?_,e.miss,e.row,e.key⟩,?_,?_⟩
  · intro i hi lt
    exact (prior i (by omega) lt).trans (h.older i hi lt)
  · intro i hi
    exact (e.frame i (by omega)).trans (chk.clean i hi)
  · exact (prior 257 (by decide) (by omega)).trans (h.anchor r)
  · rw [e.miss];simp

theorem halt (r : Room D b step) (cover : cells D ≤ step)
    (l : Layout D) (eq : D.C = Twice.prepare A t t₁ t₂)
    (bd : LabelMaterial.Bounds w D.C D.xs.get D.shift)
    (start : AtPC D a P s A t b step pc (d::ds) c x z)
    (bad : c < debit A t t₁ t₂ D.c D.shift D.v (raw D a) d)
    (site : Guest.Placed P pc (gate endPC pc)) :
    ∃ y, Local P z y (preparation (raw D a) (unit D b pc endPC w) d) ∧
      Result D s endPC b none y := by
  obtain ⟨pos,live,_,j,f,h⟩ := start
  subst pc
  unfold gate at site
  have fail := Compile.placed_right site
  rw [length] at fail
  obtain ⟨v,mv,chk⟩ := inspect r l eq bd h live (Compile.placed_left site)
  obtain ⟨y,abort,done⟩ := reject r cover h chk bad mv.live fail
  have le : preparation (raw D a) (inspectPrice D b z.pc w) d +
      GroupAbort.latePrice (D.p+b.growth).size endPC ≤
      preparation (raw D a) (unit D b z.pc endPC w) d := by
    rw [unit,preparation,preparation,Nat.mul_add]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
  have all := mv.join abort
  obtain ⟨k,lim,path⟩ := all.run
  exact ⟨y,⟨⟨k,lim.trans le,path⟩,all.time.trans (Nat.add_le_add_left le _),all.live⟩,done⟩

#print axioms gate
#print axioms enough
#print axioms reject
#print axioms halt
end CVPRelease.GroupVisit
