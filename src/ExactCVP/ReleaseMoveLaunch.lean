import ExactCVP.ReleaseMoveSlots

/-! # All caller obligations for the dynamic movement program -/
namespace CVPRelease.MoveLaunch
open LinftySVP.Algorithm (State Program)
open LinftySVP.Layered (block)
open LinftySVP.Algorithm.Structured (SameOutside)
open CVP.Parameters (Cost Schedule HasRate)
open LinkRate (mul_zero_rate const_rate)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open FlagLayout (Bases)
open FlagImage (Local)
open BasisGrid (rowBase)
open MoveLimits (addr width count height exponent)
open CountGate (output)
open MainParts (Verified Code Price Predicate append)
open GramRebase (current matrix)
open ScheduleRAM (budget)

def code : Code := fun _ => ScheduleRAM.code (block MoveReserve.prepare)
def price : Price := fun _ _ n L => (budget 9 (addr n L)).time

theorem rate (c : Schedule) (pc : ℕ) : HasRate (price c pc) 0 :=
  mul_zero_rate ((const_rate 28).add
    (SvcRate.pow_rate (MoveLimits.addr_rate.add (const_rate 12)) 2)) (const_rate 9)

variable {c : Schedule} {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {a : Bases} {s z v : State} {S H : Program}

structure Ready (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (a : Bases) (z : State) : Prop where
  previous : ∃ s v, CountGate.Ready c A t x a s v ∧ SameOutside MoveReserve.writes v.mem z.mem
  entry : MoveBank.Input (rowBase a m n) (output A x a) (exponent A x) (height A x)
    (count A x c) (width c n (cvpBits A t).length) (Twice.inputDen A t)
    (matrix (current A t x n)) z

def result : Predicate := fun c A t x z => ∃ a, Ready c A t x a z

theorem untouched {i : ℕ} (fr : SameOutside MoveReserve.writes v.mem z.mem)
    (out : 219 ≤ i ∨ MoveBank.tracked i ∧ i ≠ 105) : z.mem i = v.mem i := by
  apply fr
  unfold MoveBank.tracked at out
  simp only [MoveReserve.writes,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem verified : Verified code CountGate.result result price := by
  refine ⟨rate,?_⟩
  intro m n H c A t x v main full input live _ here
  obtain ⟨a,s,r⟩ := input
  obtain ⟨b,u,bank,_⟩ := r.before.built
  let L := (cvpBits A t).length
  have dim : v.mem 240 = (n:ℤ) :=
    (MoveControl.preserve r.keep 240 (by decide)).trans bank.header.rank
  obtain ⟨z,path,args,start,k,ptr⟩ := MoveReserve.charge dim r.saved r.computed.moveOne
    (MoveLimits.addr_le full r) live here
  have step : Local H v z (price c v.pc n L) :=
    ⟨⟨9,Nat.le_mul_of_pos_left _ (by omega),path.run_eq⟩,path.paid,path.live⟩
  obtain ⟨early,rows,_,_,_,bound⟩ := MoveLimits.locations r.before
  have rank := (Regime.runs_iff.mp main).rank
  have free := ProjectRows.free_high r.before.layout
  have row := BasisGrid.rowBase_eq a m n
  have prior : rowBase a m n + m*n ≤ output A x a := rows.trans bound
  have high : 258 ≤ rowBase a m n := by omega
  have unchanged (j : ℕ) (lo : 258 ≤ j) : z.mem j = s.mem j :=
    (untouched path.frame (.inl (by omega))).trans (MoveControl.preserve r.keep _ (by omega))
  obtain ⟨_,_,words,positive⟩ := MoveLimits.bounds full t x c
  refine ⟨z,step,path.next,a,⟨s,v,r,path.frame⟩,positive,?_,by omega,prior,by omega,
    by omega,args,start,k,ptr,?_,?_⟩
  · exact FlagBank.table bank.input.left high prior (fun i lo _ => unchanged i lo)
  · intro i hi
    exact (unchanged _ (by omega)).trans (r.before.free i hi)
  · intro j hj
    by_cases test : j = 105
    · subst j
      rw [k,Setup.bits_nat]
      have lim : MoveLimits.digits n L ≤ width c n L := by unfold width addr;omega
      exact words.trans lim
    rw [untouched path.frame (.inr ⟨hj,test⟩)]
    exact MoveLimits.small full r j hj test

def front := append CountGate.front code

theorem assembled :
    Verified front MainParts.initial result
      (MainParts.sum CountGate.front
        (MainParts.sum CanonGate.front (MainParts.sum GridGate.code GridGate.price CanonGate.price)
          CountGate.price) price) :=
  ((GridGate.verified.thenDo CanonGate.verified).thenDo CountGate.verified).thenDo verified

theorem first (c : Schedule) (S : Program) :
    MainParts.beginAt front c S = 2742+16*S.length := by
  have h := CountGate.next c S
  rw [MainParts.beginAt] at h
  rw [MainParts.beginAt,front,append,List.length_append,show (code c _).length = 9 by rfl]
  omega

#print axioms front
#print axioms verified
#print axioms assembled
#print axioms first
end CVPRelease.MoveLaunch
