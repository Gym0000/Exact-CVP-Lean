import ExactCVP.ReleaseMoveStreamCode

/-! # The remaining output interval and the two placed blocks -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

/-- The scratch word may have arbitrary initial contents. -/
structure Room (P b o m n k : ℕ) : Prop where
  scratch : 258 ≤ b-1
  sourceEnd : b + m*n ≤ P
  high : 258 ≤ o
  outputEnd : o + k*n ≤ P
  apart : Disjoint (rg b (m*n)) (rg o (k*n))
  away : b-1 ∉ rg o (k*n)

/-- Contents on entry to the draw or at the final fall-through. -/
structure Ports (P b o u h k : ℕ) (e : ℤ) {m n : ℕ} (X : Mat m n) (a : Memory) : Prop where
  room : Room P b o m n k
  first : MoveInit.Entry a P n h
  caller : MoveOne.Caller m b u o e a
  left : Edge.TableAt a b X
  free : Guest.Clean P a
  count : a (b-1) = (k : ℤ)

variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}

theorem Room.head (r : Room P b o m n (k+1)) :
    MoveOne.Arena P b o m n ∧ b-1 ∉ rg o n := by
  obtain ⟨lo,src,hi,last,apart,away⟩ := r
  rw [Nat.succ_mul] at last apart away
  have sub : rg o n ⊆ rg o (k*n+n) := by
    intro i mem
    rw [mem_rg] at *
    omega
  exact ⟨⟨by omega,hi,src,by omega,Finset.disjoint_of_subset_right sub apart⟩,fun h => away (sub h)⟩

theorem Room.tail (r : Room P b o m n (k+1)) (le : P ≤ Q) :
    Room Q b (o+n) m n k := by
  obtain ⟨lo,src,hi,last,apart,away⟩ := r
  rw [Nat.succ_mul] at last apart away
  have sub : rg (o+n) (k*n) ⊆ rg o (k*n+n) := by
    intro i mem
    rw [mem_rg] at *
    omega
  exact ⟨lo,src.trans le,by omega,by omega,Finset.disjoint_of_subset_right sub apart,
    fun h => away (sub h)⟩

theorem Ports.entry (p : Ports P b o u h (k+1) e X a) :
    MoveOne.Entry P b o u h e X a := ⟨p.room.head.1,p.first,p.caller,p.left,p.free⟩

theorem init_keep (fr : SameOutside (initWrites b) a t)
    (i : ℕ) (hi : 100 ≤ i) (ne : i ≠ b-1) : t i = a i := by
  apply fr
  simp only [initWrites,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem advance_keep (fr : SameOutside (advanceWrites b) a t)
    (i : ℕ) (hi : 100 ≤ i) (dest : i ≠ 104) (ne : i ≠ b-1) : t i = a i := by
  apply fr
  simp only [advanceWrites,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem init_runs (lo : 258 ≤ b-1) (hi : b ≤ W.hi) (bound : k ≤ W.hi)
    (source : a 101 = (b : ℤ)) (count : a 105 = (k : ℤ)) :
    Runs W initText a 3 (initWrites b) (fun t => t (b-1) = (k : ℤ)) ∧
    PrefixIn initText a 3 (initWrites b) := by
  obtain ⟨_,path,out⟩ := init_exact lo hi bound source count
  exact ⟨path.runs out,path.writes⟩

theorem advance_runs (lo : 258 ≤ b-1) (hi : b ≤ W.hi) (out : o+n ≤ W.hi)
    (bound : k+1 ≤ W.hi) (source : a 101 = (b : ℤ)) (rank : a 210 = (n : ℤ))
    (dest : a 104 = (o : ℤ)) (count : a (b-1) = ((k+1 : ℕ) : ℤ)) :
    Runs W advanceText a 6 (advanceWrites b)
      (fun t => t (b-1) = (k : ℤ) ∧ t 22 = (k : ℤ) ∧ t 104 = ((o+n : ℕ) : ℤ)) ∧
    PrefixIn advanceText a 6 (advanceWrites b) := by
  obtain ⟨_,path,post⟩ := advance_exact lo hi out bound source rank dest count
  exact ⟨path.runs post,path.writes⟩

theorem start (d : Room P b o m n k) (entry : MoveOne.Entry P b o u h e X s.mem)
    (count : s.mem 105 = (k : ℤ)) (hi : P ≤ W.hi) (bound : k ≤ W.hi)
    (live : s.halted = false) (site : At H s.pc (initProgram s.pc)) :
    ∃ v, QueryRAM.Returned W H s v initText 3 3 (initWrites b) ∧ v.pc = s.pc+3 ∧
      Ports P b o u h k e X v.mem := by
  have := d.sourceEnd
  have := d.scratch
  obtain ⟨t,path,word⟩ := init_exact d.scratch (by omega : b ≤ W.hi) bound entry.caller.source count
  obtain ⟨v,eq,pc,_,span⟩ := path.steps s rfl
  subst t
  have ret := IssuedClip.billed path init_det live site (span H live site _ le_rfl).run le_rfl
  have keep := init_keep ret.frame
  refine ⟨v,ret,pc,d,⟨?_,?_,?_⟩,entry.caller.keep (fun i _ _ => keep i (by omega) (by omega)),?_,?_,word⟩
  · exact (keep _ (by decide) (by omega)).trans entry.first.rank
  · exact (keep _ (by decide) (by omega)).trans entry.first.height
  · exact (keep _ (by decide) (by omega)).trans entry.first.base
  · intro i j
    exact (keep _ (by omega) (by omega)).trans (entry.left i j)
  · intro i hi
    exact (keep _ (by omega) (by omega)).trans (entry.free i hi)

theorem advance (d : Room P b o m n (k+1)) (le : P ≤ Q)
    (entry : MoveOne.Entry Q b o u h e X s.mem) (count : s.mem (b-1) = ((k+1 : ℕ) : ℤ))
    (hi : P ≤ W.hi) (bound : k+1 ≤ W.hi)
    (live : s.halted = false) (site : At H s.pc (advanceProgram s.pc)) :
    ∃ v, QueryRAM.Returned W H s v advanceText 6 6 (advanceWrites b) ∧ v.pc = s.pc+6 ∧
      Ports Q b (o+n) u h k e X v.mem ∧ v.mem 22 = (k : ℤ) := by
  have := d.sourceEnd
  have := d.scratch
  obtain ⟨t,path,word,test,dest⟩ := advance_exact d.scratch (by omega : b ≤ W.hi)
    (d.head.1.outputEnd.trans hi) bound entry.caller.source entry.first.rank entry.caller.output count
  obtain ⟨v,eq,pc,_,span⟩ := path.steps s rfl
  subst t
  have ret := IssuedClip.billed path advance_det live site (span H live site _ le_rfl).run le_rfl
  have keep := advance_keep ret.frame
  have reg (i : ℕ) (lo : 100 ≤ i) (hi : i < 258) (dif : i ≠ 104) : v.mem i = s.mem i :=
    keep i lo dif (by omega)
  refine ⟨v,ret,pc,⟨d.tail le,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,dest⟩,?_,?_,word⟩,test⟩
  · exact (reg _ (by decide) (by decide) (by decide)).trans entry.first.rank
  · exact (reg _ (by decide) (by decide) (by decide)).trans entry.first.height
  · exact (reg _ (by decide) (by decide) (by decide)).trans entry.first.base
  · exact (reg _ (by decide) (by decide) (by decide)).trans entry.caller.rows
  · exact (reg _ (by decide) (by decide) (by decide)).trans entry.caller.source
  · exact (reg _ (by decide) (by decide) (by decide)).trans entry.caller.scale
  · exact (reg _ (by decide) (by decide) (by decide)).trans entry.caller.exponent
  · intro i j
    exact (keep _ (by omega) (by omega) (by omega)).trans (entry.left i j)
  · intro i hi
    exact (keep _ (by omega) (by omega) (by omega)).trans (entry.free i hi)

end CVPRelease.MoveStream
