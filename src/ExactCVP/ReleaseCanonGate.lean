import ExactCVP.ReleaseMoveReserve
import ExactCVP.ReleaseCanonRowsGreedy

/-!
# Exact scoring data for every replay, including unsuccessful preprocessing

The adaptive solver sees canonical rational fields. The transient
denominator retained by the flag still represents the basis, but is
never substituted for the new denominator in signed triangle calls.
-/
namespace CVPRelease.CanonGate
open LinftySVP.Algorithm (Program State Memory bits)
open CVP.Parameters (Cost Schedule HasRate)
open LinkRate (const_rate rank_rate length_rate scale_rate mul_zero_rate)
open Spec (Basis cvpBits)
open FlagLayout (Bases)
open Greedy (Tapes replay)
open GramRebase (current stageWidth stage_rate)
open MainParts (Code Price Predicate Verified large beginAt append)
open BasisGrid (frontier fieldBase rowBase gridBase)
open CanonRows (extra nextFree)
open LargeGate (Main link)

def code : Code := fun _ => CanonRows.program
def price : Price := fun _ pc n L =>
  CanonRows.timePoly L n (stageWidth L) (MainPrice.space n L) pc
def room : Cost := fun n L => MainPrice.space n L + extra L n

theorem extra_rate : HasRate (fun n L => extra L n) 0 :=
  ((const_rate 2).add (scale_rate 3 ((mul_zero_rate length_rate rank_rate).add length_rate))).add
    length_rate

theorem room_rate : HasRate room 0 := MainPrice.space_rate.add extra_rate

theorem price_rate (c : Schedule) (pc : ℕ) : HasRate (price c pc) 0 := by
  have l := length_rate
  have n := rank_rate
  have k := const_rate
  have b := ((((MainPrice.space_rate.add (k pc)).add extra_rate).add n).add (k 78))
  have dim := (mul_zero_rate l n).add l
  have coef := (mul_zero_rate dim stage_rate).add ((MainPrice.denom stage_rate).add n)
  have q := ((coef.add (k 1)).add b).add (k 3)
  exact mul_zero_rate (((k 1).add (scale_rate 3 b)).add (mul_zero_rate q q))
    ((scale_rate 38 dim).add (k 58))

variable {c : Schedule} {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {x : Tapes n} {a : Bases} {s : State} {H : Program}

def start (A : Basis m n) (x : Tapes n) (a : Bases) :=
  frontier a m n (Grid.entryBits (replay A x n).basis)

structure Ready (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (a : Bases) (s : State) : Prop where
  layout : FlagLayout.Layout (cvpBits A t).length m n a
  built : ∃ b v, CanonRows.Resident c (cvpBits A t).length a (current A t x n)
    (GramScale.rhs A t) (Twice.inputDen A t) (replay A x n).basis
    (stageWidth (cvpBits A t).length) b s.mem ∧
    CanonRows.Result (start A x a) (stageWidth (cvpBits A t).length) (replay A x n).basis t v s.mem
  original : BasisGrid.Payload A t a (current A t x n) (replay A x n).change s.mem
  fields : s.mem 209 = (fieldBase a m n:ℤ)
  free : Guest.Clean (nextFree (start A x a) m n) s.mem
  size : start A x a ≤ MainPrice.space n (cvpBits A t).length
  next : nextFree (start A x a) m n ≤ room n (cvpBits A t).length

def result : Predicate := fun c A t x s => ∃ a, Ready c A t x a s

theorem verified : Verified code GridGate.result result price := by
  refine ⟨price_rate,?_⟩
  intro m n H c A t x s _ full input live _ here
  let L := (cvpBits A t).length
  obtain ⟨a,r⟩ := input
  let f := start A x a
  have dim : m ≤ L := (InputBounds.input full t).rows
  have den := (CacheRAM.wire_den A t).2.trans ((InputBounds.length_le_W _).trans (UpdateRows.width_le L).1)
  have small := GramRebase.stage_small t x full n
  have rep := GramRebase.at_stage t x full n
  obtain ⟨v,grid⟩ := r.grid
  have entry := CanonRows.of_grid r.layout grid r.original (CanonRows.field_bound rep small den)
  obtain ⟨z,act⟩ := CanonRows.placed entry live here
  have atFree : f ≤ MainPrice.space n L := by
    have h := r.cap
    rw [grid.profile.next,Int.toNat_natCast] at h
    exact h
  have bound : CanonRows.timePoly m n (stageWidth L) f.size s.pc.size ≤ price c s.pc n L := by
    have w := (Nat.size_le.mpr Nat.lt_two_pow_self).trans atFree
    have hp : s.pc.size ≤ s.pc := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold price
    rw [CanonRows.polynomial,CanonRows.polynomial]; gcongr
  have paid := act.polynomial.trans (Nat.add_le_add_left bound _)
  have hz : z ∈ (LinftySVP.Algorithm.run H (CanonRows.ticks m n) s).support := by rw [act.law];simp
  have ticks := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks hz act.live).trans paid)
  have keep := act.result.frame.resident r.layout grid
  have high := entry.highFree
  have ptr : z.mem 209 = (fieldBase a m n:ℤ) := (act.physical.frame 209
    (by rw [CanonRows.mem_writes];omega)).trans grid.pointer
  have cap : nextFree f m n ≤ room n L := by
    rw [CanonRows.next_eq,room,extra,extra]; gcongr
  refine ⟨z,⟨⟨_,ticks,act.law⟩,paid,act.live⟩,by rw [code,CanonRows.length,act.pc],
    a,r.layout,⟨v,s.mem,keep,act.result⟩,?_,ptr,?_,atFree,cap⟩
  · exact act.result.frame.payload r.layout r.original
  · exact fun j hj => act.result.clean _ ((Nat.le_add_right ..).trans hj)

def front := append GridGate.code code
def compile (tail : Main) := link (large front tail)

theorem next (c : Schedule) (S : Program) :
    beginAt front c S = 2569 + 16*S.length := by
  rw [beginAt,front,append,GridGate.code,code,List.length_append,
    BasisGrid.length,CanonRows.length,LargeGate.entry]; omega

theorem quantitative {tail : Main} (h : MainParts.Pending front result tail) :
    Public.QuantitativeReduction (compile tail) :=
  MainParts.quantitative (GridGate.verified.thenDo verified) h

#print axioms compile
#print axioms verified
#print axioms price_rate
#print axioms next
#print axioms quantitative
end CVPRelease.CanonGate
