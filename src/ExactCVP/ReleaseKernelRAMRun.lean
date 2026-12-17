import ExactCVP.ReleaseKernelRAMFill

/-! # Returning execution and the projection of Rect.prepare -/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GDD.External.GFH (Residues)
open Edge (ExactRun)

variable {W : Window} {s u : Memory} {p q n P : ℕ} {z : Residues n P}

/-- The rejection path never writes the destination, even temporarily. -/
def footprint (q : ℕ) (D : Option (Forced.IntMatrix n)) : Finset ℕ :=
  match D with
  | none => scratch
  | some _ => writes q n

theorem footprint_sub (q : ℕ) (D : Option (Forced.IntMatrix n)) : footprint q D ⊆ writes q n := by
  cases D
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

/-- This is a specification-side readout of the returned memory. -/
def readChange (n q : ℕ) (read : ℕ → ℤ) : Option (Forced.IntMatrix n) :=
  if read 227 = 1 then some (fun i k => read (q+i.val*n+k.val)) else none

theorem Output.read {D : Option (Forced.IntMatrix n)} (h : Output q D u) :
    readChange n q u = D := by
  cases D with
  | none =>
    change u 227 = 0 at h
    simp [readChange,h]
  | some B =>
    obtain ⟨flag, data⟩ := h
    rw [readChange, ite_eq_left flag]
    exact congrArg some (Matrix.ext data)

theorem Output.flag {D : Option (Forced.IntMatrix n)} (h : Output q D u) :
    u 227 = if D.isSome then 1 else 0 := by
  cases D with
  | none => exact h
  | some B => exact h.1

theorem Output.words {D : Forced.IntMatrix n} (h : Output q (some D) u) :
    WordsAt u q (zm D) := (Edge.tableAt_iff_words (X := fun i k => D i k)).mp h.2

variable [NeZero P]

theorem accept_run (l : Layout W p q n) (t : Tested p q z s)
    (hw : width P.size ≤ W.width) :
    Runs W accept s (fillTicks n+1) (writes q n)
      (Output q (some (matrix z (choice z).1 (Nat.gcdA (choice z).2 P)))) := by
  have hc := t.small
  rw [t.ready.coef] at hc
  obtain ⟨v,k,path,rate,out,fr,pre⟩ := fill_run l t.ready (choice_bounds z).1 hc hw
  have filling : ExactRun W fill s v k (loopWrites q n) := ⟨path,fr,pre⟩
  have room := l.room
  have done := constant (s := v) (E := writes q n) 227 1 room
    (by rw [mem_writes]; left; exact .inl rfl) (address_word (i := 1) (by omega))
  have all := (filling.enlarge loop_sub).seq done
  refine ⟨_,_,all.steps,Nat.add_le_add_right rate 1,⟨?_,?_⟩,all.frame,all.writes⟩
  · simp [Finsupp.update_apply]
  · intro i k
    have := l.dstHigh
    have ne : addr q n i.val k.val ≠ 227 := by unfold addr; omega
    simpa [Finsupp.update_apply,ne] using out i k

theorem dispatch_reject (l : Layout W p q n) (t : Tested p q z s) (off : ¬0 < s 46) :
    ∃ u, ExactRun W dispatch s u 4 scratch ∧ u 227 = 0 := by
  have path := constant (s := s) (E := scratch) 227 0 l.room
    (mem_scratch.mpr (.inl rfl)) (Nat.zero_le _)
  refine ⟨_,branch_off (r := 46) l.room off (t.wide l) ctrl_scratch path,?_⟩
  simp [show ctl = 256 from rfl, Finsupp.update_apply]

theorem Tested.change_test (t : Tested p q z s) :
    change z = if 0 < s 46 then some (matrix z (choice z).1 (Nat.gcdA (choice z).2 P))
      else none := by
  simp only [change_eq, t.test, Int.natCast_pos]

theorem machine (l : Layout W p q n) (h : Input p q z s) (hw : width P.size ≤ W.width) :
    Runs W code s (ticks n P.size) (footprint q (change z)) (Output q (change z)) := by
  obtain ⟨v,k,start,rate,t⟩ := select_exact l h hw
  rw [t.change_test]
  by_cases on : 0 < v 46
  · rw [ite_eq_left on]
    obtain ⟨u,b,path,price,out,fr,pre⟩ := accept_run l t hw
    have runAccept : ExactRun W accept v u b (writes q n) := ⟨path,fr,pre⟩
    have all := (start.enlarge Finset.subset_union_left).seq
      (branch_on (r := 46) (b := reject) l.room on (t.wide l) runAccept)
    exact ⟨u,_,all.steps,by unfold ticks; omega,out,all.frame,all.writes⟩
  · rw [ite_eq_right on]
    obtain ⟨u,last,flag⟩ := dispatch_reject l t on
    have all := start.seq last
    exact ⟨u,_,all.steps,by unfold ticks fillTicks; omega,flag,all.frame,all.writes⟩

/-- Matrix part of the rectangular preparation, including its value on failure.
This version uses a single static write set independent of the decision. -/
theorem prepare_run {m : ℕ} (A : Spec.Basis m n) (l : Layout W p q n) (h : Input p q z s)
    (hw : width P.size ≤ W.width) :
    Runs W code s (ticks n P.size) (writes q n) (fun u =>
      Input p q z u ∧ Output q ((Rect.prepare A z).map Prod.fst) u ∧
      readChange n q u = (Rect.prepare A z).map Prod.fst ∧
      u 227 = if (Rect.prepare A z).isSome then 1 else 0) := by
  have sub := footprint_sub q (change z)
  refine (machine l h hw).mono sub le_rfl (fun u fr post => ?_)
  rw [prepare_projection]
  have flag := post.flag
  rw [← prepare_projection A, Option.isSome_map] at flag
  exact ⟨h.keep l (fr.mono sub),post,post.read,flag⟩

theorem accepted_bits {D : Forced.IntMatrix n} (h : change z = some D) (i k : Fin n) :
    bits (D i k) ≤ P.size := by
  rw [change_eq] at h
  split at h
  · cases h
    exact matrix_bits ..
  · contradiction

#print axioms readChange
#print axioms machine
#print axioms prepare_run

end CVPRelease.KernelRAM

