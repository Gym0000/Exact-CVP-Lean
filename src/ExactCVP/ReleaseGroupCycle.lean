import ExactCVP.ReleaseGroupState

/-! # Charged conditional and backward jumps of the dense traversal -/
namespace CVPRelease.GroupCycle

open LinftySVP.Algorithm (Program State Memory WellFormed)
open GroupGate (Data)
open GroupEngine (Budget)
open GroupState (Room Store Result AtPC)
open Spec (Basis Coeff)
open FlagImage (Local Stage)
open SmallDispatch (branchFee branch)

abbrev Visit := ℕ → ℕ → Program

def head (endPC pc : ℕ) : Program := [.jmpPos 186 (pc+2),.jmpPos 173 endPC]
def back (v : Visit) (endPC pc : ℕ) := pc+2+(v endPC (pc+2)).length
def code (v : Visit) (endPC pc : ℕ) : Program :=
  head endPC pc ++ (v endPC (pc+2) ++ [.jmpPos 173 pc])

theorem length (v : Visit) (endPC pc : ℕ) :
    (code v endPC pc).length = 2 + ((v endPC (pc+2)).length + 1) := by
  rw [code,List.length_append,List.length_append]; rfl

structure Sites (P : Program) (v : Visit) (endPC pc : ℕ) : Prop where
  forward : P[pc]? = some (.jmpPos 186 (pc+2))
  leave : P[pc+1]? = some (.jmpPos 173 endPC)
  inside : Guest.Placed P (pc+2) (v endPC (pc+2))
  again : P[back v endPC pc]? = some (.jmpPos 173 pc)

variable {m n j f c step pc endPC : ℕ} {v : Visit} {D : Data m n} {a : D.Draw}
    {P : Program} {s z : State} {A : Basis m n} {t : Fin m → ℚ} {b : Budget}
    {x : Option (Coeff n)} {ds : List (Coeff n)} {d : Coeff n}

theorem sites (site : Guest.Placed P pc (code v endPC pc)) : Sites P v endPC pc := by
  unfold code at site
  have first := Compile.placed_left site
  have more := Compile.placed_right site
  rw [show (head endPC pc).length = 2 from rfl] at more
  exact ⟨first 0 (by simp [head]),first 1 (by simp [head]),Compile.placed_left more,
    Compile.placed_right more 0 (by simp)⟩

def first (D : Data m n) (pc : ℕ) := branchFee (pc+2) D.Q.size
def last (D : Data m n) (b : Budget) (target : ℕ) := branchFee target (D.p+b.growth).size

theorem forward (p : Sites P v endPC pc)
    (start : AtPC D a P s A t b step pc ds c x z) :
    ∃ y, Local P z y (first D pc) ∧
      AtPC D a P s A t b step (if 0 < ds.length then pc+2 else pc+1) ds c x y := by
  obtain ⟨whereAt,on,wf,j,f,h⟩ := start
  have step := p.forward
  rw [← whereAt] at step
  obtain ⟨y,move,mem,next⟩ := branch 186 (by decide) h.bank.remaining (Nat.size_le_size h.left) on step
  rw [whereAt] at move next
  exact ⟨y,move,next,move.live,move.well wf,j,f,mem.symm ▸ h⟩

theorem enter (p : Sites P v endPC pc)
    (start : AtPC D a P s A t b step pc (d::ds) c x z) :
    ∃ y, Local P z y (first D pc) ∧ AtPC D a P s A t b step (pc+2) (d::ds) c x y := by
  simpa only [List.length_cons,Nat.zero_lt_succ,ite_true] using forward p start

theorem exit_jump (start : AtPC D a P s A t b step pc ds c x z)
    (r : Room D b step) (here : P[pc]? = some (.jmpPos 173 endPC)) :
    ∃ y, Local P z y (last D b endPC) ∧ AtPC D a P s A t b step endPC ds c x y := by
  obtain ⟨whereAt,on,wf,j,f,h⟩ := start
  rw [← whereAt] at here
  obtain ⟨y,move,mem,next⟩ := branch 173 (by decide) h.bank.free
    (Nat.size_le_size (h.end_le r)) on here
  have pos : 0 < f := (by decide : 0 < 265).trans_le (r.high.trans h.free)
  rw [ite_eq_left pos] at next
  exact ⟨y,move,next,move.live,move.well wf,j,f,mem.symm ▸ h⟩

theorem leave (p : Sites P v endPC pc) (r : Room D b step)
    (start : AtPC D a P s A t b step pc [] c x z) :
    ∃ y, Local P z y (first D pc + last D b endPC) ∧ Result D s endPC b x y := by
  obtain ⟨u,run,endAt⟩ := forward p start
  rw [List.length_nil,ite_eq_right (by decide)] at endAt
  obtain ⟨y,ret,loc,live,_,_,_,h⟩ := exit_jump endAt r p.leave
  exact ⟨y,run.join ret,h.done r loc live rfl⟩

#print axioms code
#print axioms sites
#print axioms forward
#print axioms exit_jump
#print axioms leave
end CVPRelease.GroupCycle
