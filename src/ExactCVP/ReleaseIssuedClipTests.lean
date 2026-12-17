import ExactCVP.ReleaseIssuedClipCoin
import ExactCVP.ReleaseIssuedClipDispatch

/-! # Distinguishable zero outcomes and real execution of the no-call arms -/

namespace CVPRelease.IssuedClip.Boundary

open LinftySVP.Algorithm (Program State Memory run init)
open LinftySVP.Algorithm.Structured (At)
open CVPBase.Encoding (Signed)
open Decode.Boundary (tagged stored)
open Spec (Basis Coeff)

/-- A present pair of zero fields produces the same output words as a
failed parse but is still distinguishable through register 2 and the table. -/
theorem presentZero (old : ℕ → ℤ) (u : ℕ) :
    ∃ y v, Case old u (tagged [true,false,false,false,false]) y v ∧
      v.state.mem 2 = 1 ∧ Issued.read 2 v.state.mem = some 0 ∧
      v.value = 0 ∧ v.state.mem 285 = 0 ∧ v.state.mem 286 = 0 := by
  obtain ⟨y,v,h⟩ := execute_case old u (tagged [true,false,false,false,false])
  let fields : List Signed := [⟨[],false⟩,⟨[],false⟩]
  have yes : Issued.read 2 y.state.mem = some 0 := by
    rw [h.reply.1]
    exact (Decode.reply_some_iff (by decide : 0 < 2)).mpr
      ⟨fields,stored h.words,le_trans (by decide) Issued.Boundary.room,by decide⟩
  have read := h.reply.2.trans yes
  have on : v.state.mem 2 = 1 := by
    unfold Issued.read Decode.observe at read
    split at read
    · assumption
    · contradiction
  have zero : v.value = 0 := by
    rw [h.visit.answer,yes]
    change Moves.clip basis u (call.decode 0) = 0
    rw [NetTape.decode_zero,clip_zero]
  have out := h.result
  rw [zero] at out
  exact ⟨y,v,h,on,read,zero,out 0,out 1⟩

def branchHost (S : Program) : Program :=
  [.halt,.halt,.halt] ++ dispatchProgram 3 S ++ [.randBit 18,.halt]

/-- Deliberately leave the query arguments, the output and the bank dirty. -/
noncomputable def localEntry (s : Memory) (n : ℕ) (a : ℤ) : State :=
  { init ((((s.update 220 a).update 227 0).update 231 n).update 245 258) with pc := 3 }

theorem branchSite (S : Program) :
    At (branchHost S) 3 (dispatchProgram 3 S) := by
  intro i hi
  unfold branchHost
  rw [List.getElem?_append_left (by rw [List.length_append]; exact Nat.add_lt_add_left hi 3),
    List.getElem?_append_right (by simp)]
  simp

theorem padEmpty (S : Program) (s : Memory) :
    ∃ v, Skipped (branchHost S) S (localEntry s 0 0) v 258 0 false ∧
      run (branchHost S) 16 (localEntry s 0 0) = PMF.pure v ∧
      v.mem 216 = 0 ∧ v.mem 258 = s 258 ∧ v.mem 255 = s 255 := by
  have plan : MovePlan.Output (0 : Basis 0 0) 258 (localEntry s 0 0).mem .padding := by
    simp [MovePlan.Output,localEntry,init,FasterSVP.RAM.init,Finsupp.update_apply]
  have rank : (localEntry s 0 0).mem 231 = (↑(0 : ℕ) : ℤ) := by
    simp [localEntry,init,FasterSVP.RAM.init,Finsupp.update_apply]
  have ptr : (localEntry s 0 0).mem 245 = (↑(258 : ℕ) : ℤ) := by
    simp [localEntry,init,FasterSVP.RAM.init,Finsupp.update_apply]
  obtain ⟨v,h,flag,law⟩ := padding (by decide) plan rank ptr rfl (branchSite S)
  refine ⟨v,h,law,flag,?_,?_⟩
  all_goals rw [h.frame _ (by rw [mem_local]; omega)]
  all_goals simp [localEntry,init,FasterSVP.RAM.init,Finsupp.update_apply]

theorem rejectPair (S : Program) (s : Memory) :
    ∃ v, Skipped (branchHost S) S (localEntry s 2 1) v 258 2 true ∧
      run (branchHost S) 26 (localEntry s 2 1) = PMF.pure v ∧
      v.mem 216 = 1 ∧ v.mem 258 = 0 ∧ v.mem 259 = 0 ∧ v.mem 260 = s 260 := by
  have plan : MovePlan.Output (0 : Basis 3 2) 258 (localEntry s 2 1).mem .rejected := by
    simp [MovePlan.Output,localEntry,init,FasterSVP.RAM.init,Finsupp.update_apply]
  have rank : (localEntry s 2 1).mem 231 = (↑(2 : ℕ) : ℤ) := by
    simp [localEntry,init,FasterSVP.RAM.init,Finsupp.update_apply]
  have ptr : (localEntry s 2 1).mem 245 = (↑(258 : ℕ) : ℤ) := by
    simp [localEntry,init,FasterSVP.RAM.init,Finsupp.update_apply]
  obtain ⟨v,h,flag,law⟩ := rejected (by decide) plan rank ptr rfl (branchSite S)
  refine ⟨v,h,law,flag,h.result.zeros 0,h.result.zeros 1,?_⟩
  rw [h.frame _ (by rw [mem_local]; omega)]
  simp [localEntry,init,FasterSVP.RAM.init,Finsupp.update_apply]

end CVPRelease.IssuedClip.Boundary
