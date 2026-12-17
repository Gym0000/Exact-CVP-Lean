import ExactCVP.ReleaseCanonGate

/-! # The real repetition count and the surviving grid, scoring and basis data -/
namespace CVPRelease.CountGate
open LinftySVP.Algorithm (Program State Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open CVP.Parameters (Cost Schedule HasRate)
open LinkRate (const_rate rank_rate length_rate scale_rate mul_zero_rate)
open Spec (Basis cvpBits)
open FlagLayout (Bases)
open Greedy (Tapes replay)
open GramRebase (current stageWidth stage_rate)
open MainParts (Code Price Predicate Verified large beginAt append)
open BasisGrid (frontier fieldBase rowBase gridBase)
open CanonGate (start)
open LargeGate (Main link)
open ScheduleRAM (budget)

def code : Code := fun _ => MoveControl.program
def width (c : Schedule) : Cost := fun n L =>
  L + MainPrice.space n L + CanonGate.room n L + MainPrice.space n L + MainPrice.space n L +
    stageWidth L + c.q.size + stageWidth L
def price : Price := fun c pc n L => (budget 9 (width c n L)).time + MainPrice.setup c (pc+9) n L

theorem width_rate (c : Schedule) : HasRate (width c) 0 := by
  have b := MainPrice.space_rate
  exact ((((((length_rate.add b).add CanonGate.room_rate).add b).add b).add stage_rate).add
    (const_rate c.q.size)).add stage_rate

theorem rate (c : Schedule) (pc : ℕ) : HasRate (price c pc) 0 := by
  have w := (width_rate c).add (const_rate 12)
  have init := mul_zero_rate ((const_rate 28).add (SvcRate.pow_rate w 2)) (const_rate 9)
  exact init.add (MainPrice.setup_rate c (pc+9))

variable {c : Schedule} {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {x : Tapes n} {a : Bases} {s z : State} {H : Program}

def output (A : Basis m n) (x : Tapes n) (a : Bases) := CanonRows.nextFree (start A x a) m n

structure Ready (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (a : Bases) (s z : State) : Prop where
  before : CanonGate.Ready c A t x a s
  keep : SameOutside MoveControl.writes s.mem z.mem
  saved : MoveControl.Saved m (rowBase a m n) (output A x a) (gridBase a m n)
    (GridRAM.count m n (Grid.entryBits (replay A x n).basis)) (Grid.entryBits (replay A x n).basis)
    (Twice.inputDen A t) z.mem
  computed : MoveCount.Result (replay A x n).basis c (fieldBase a m n) z.mem

def result : Predicate := fun c A t x z => ∃ a s, Ready c A t x a s z

theorem bounds (r : CanonGate.Ready c A t x a s) (full : LinearIndependent ℚ A.col) :
    let g := Grid.entryBits (replay A x n).basis
    let L := (cvpBits A t).length
    fieldBase a m n ≤ MainPrice.space n L ∧
    MoveControl.inputBits m (rowBase a m n) (output A x a) (gridBase a m n)
      (GridRAM.count m n g) g c.q (Twice.inputDen A t) ≤ width c n L := by
  intro g L
  let p := start A x a
  have den := (CacheRAM.wire_den A t).2.trans ((InputBounds.length_le_W _).trans (UpdateRows.width_le L).1)
  have gBound : g ≤ stageWidth L := BasisGrid.entry_bound (GramRebase.at_stage t x full n)
    (GramRebase.stage_small t x full n) den
  have h := r.size
  have k : gridBase a m n ≤ p := Nat.le_add_right ..
  have l : GridRAM.count m n g ≤ p := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_add_left ..)
  have rows : rowBase a m n ≤ p := (Nat.le_add_right _ (m*n)).trans
    ((BasisGrid.rows_end ..).trans (BasisGrid.after_le ..))
  have src := BasisGrid.gridBase_eq a m n
  have phys : fieldBase a m n ≤ gridBase a m n := by rw [src];exact Nat.le_add_right ..
  have small (i : ℕ) : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
  have hm := (InputBounds.input full t).rows
  have hi : output A x a ≤ CanonGate.room n L := r.next
  refine ⟨phys.trans (k.trans h),?_⟩
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ((small m).trans hm)
      ((small _).trans (rows.trans h))) ((small _).trans hi)) ((small _).trans (k.trans h)))
        ((small _).trans (l.trans h))) ((small _).trans gBound)) _) den

theorem verified : Verified code CanonGate.result result price := by
  refine ⟨rate,?_⟩
  intro m n H c A t x s _ full input live _ pl
  let L := (cvpBits A t).length
  obtain ⟨a,r⟩ := input
  obtain ⟨b,v,stable,old⟩ := r.built
  obtain ⟨cap,fit⟩ := bounds r full
  have size := InputBounds.input full t
  have h : MoveControl.Header m (rowBase a m n) (output A x a) (gridBase a m n)
      (GridRAM.count m n (Grid.entryBits (replay A x n).basis)) (Grid.entryBits (replay A x n).basis)
      c.q (Twice.inputDen A t) s.mem :=
    ⟨stable.header.rows,stable.input.args.left,stable.header.den,old.pointers.next,
      stable.header.divisor,stable.profile.base,stable.profile.count,stable.profile.measured⟩
  obtain ⟨z,mv,pc,keep,save,computed⟩ := MoveControl.placed h fit r.fields
    stable.canonical.fields (BasisGrid.field_high r.layout) cap size.rows
    (size.state x n).basisLength live pl
  exact ⟨z,mv,by rw [code,MoveControl.length,pc],a,s,r,keep,save,computed⟩

def front := append CanonGate.front code
def compile (tail : Main) := link (large front tail)

theorem next (c : Schedule) (S : Program) :
    beginAt front c S = 2733 + 16*S.length := by
  have h := CanonGate.next c S
  rw [beginAt] at h
  rw [beginAt,front,append,List.length_append,code,MoveControl.length]; omega

theorem quantitative {tail : Main} (h : MainParts.Pending front result tail) :
    Public.QuantitativeReduction (compile tail) :=
  MainParts.quantitative ((GridGate.verified.thenDo CanonGate.verified).thenDo verified) h

#print axioms compile
#print axioms bounds
#print axioms verified
#print axioms next
#print axioms quantitative
end CVPRelease.CountGate
