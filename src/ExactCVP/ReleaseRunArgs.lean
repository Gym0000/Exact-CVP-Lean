import ExactCVP.ReleaseWalkGate
import ExactCVP.ReleaseGridArgs

/-! # The stored grid loop parameters at the end of the shared Gram pass -/
namespace CVPRelease.RunArgs
open LinftySVP.Algorithm (State Program)
open CVP.Parameters (Schedule Fits Cost HasRate hot cold)
open Spec (Basis Coeff cvpBits)
open Greedy (replay Tapes)
open LinkRate (rank_rate const_rate mul_zero_rate scale_rate)
open FlagImage (Local)
open CountGate (output)
open GridArgs (hotCount)
open MoveLimits (upper upper_rate)

variable {c : Schedule} {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {P S Z : Program} {U : Cost} {T : ℕ → ℕ} {s : State}

def price (c : Schedule) (pc : ℕ) : Cost :=
  fun n L => GridArgs.timeBudget n (upper n L) c.q.size pc.size

theorem rate (c : Schedule) (pc : ℕ) : HasRate (price c pc) 0 := by
  have r := const_rate (pc.size+40+10)
  have b := (((scale_rate 4 upper_rate).add (scale_rate 132 rank_rate)).add
    (const_rate c.q.size)).add (const_rate 100)
  have q := (b.add r).add (const_rate 3)
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 r)).add (mul_zero_rate q q))
    ((const_rate 32).add (scale_rate 665 rank_rate))

theorem count (A : Basis m n) (h : us ∈
    (ForestInput.moving A RecPlan.fair (NetCall.service S U) c 4).support) :
    us.length = hotCount A c := by
  rw [ForestInput.moving_law] at h
  rw [hotCount,GridArgs.height,Moves.height_eq]
  exact (RobustNet.sample_support A _ h).1

structure StateAt (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (v : State) : Prop where
  previous : ∃ a f s u, GridInput.Input c A t x us a f s ∧
    AfterStream.Output c A t x us f s u ∧
    GridArgs.Physical (replay A x n).basis c (output A x a) u.mem v.mem
  hot : GridArgs.hotRows n v.mem = us
  short : GridArgs.coldRows n v.mem = ForestInput.prefixOf (replay A x n).basis (cold c n) 4 us
  counters : GridArgs.Counters c n (GridArgs.height (replay A x n).basis) v.mem
  live : v.halted = false
  well : LinftySVP.Algorithm.WellFormed v

theorem read_eq {o k : ℕ} (hk : us.length = k) (stored : Edge.TableAt s.mem o us.get) :
    MoveStream.read s.mem n o k = us := by
  subst k
  apply List.ext_getElem (MoveStream.read_length ..)
  intro i _ hi
  rw [MoveStream.read_get _ _ _ _ _ hi]
  exact funext (stored ⟨i,hi⟩)

theorem charged {L o : ℕ} (B : Basis m n) (hq : 0 < c.q)
    (input : GridArgs.Input c n (GridArgs.height B) o s.mem)
    (height : GridArgs.height B ≤ upper n L) (live : s.halted = false)
    (site : Guest.Placed P s.pc (GridArgs.code s.pc)) :
    ∃ z, Local P s z (price c s.pc n L) ∧ z.pc = s.pc+40 ∧ GridArgs.Physical B c o s.mem z.mem := by
  obtain ⟨z,call,out,path,pc,alive,time,_⟩ := GridArgs.placed_run input live site
  have bill : z.time ≤ s.time + price c s.pc n L := by
    apply time.trans
    rw [price,DenomRAM.addrLen_eq]
    change _ ≤ s.time + GridArgs.timeBudget n (upper n L) _ (LinftySVP.Algorithm.addressBits _)
    simp only [GridArgs.timeBudget,GridArgs.clock,GridArgs.width]
    gcongr
  have mem : z ∈ (LinftySVP.Algorithm.run P (GridArgs.ticks c n) s).support := by rw [path];simp
  exact ⟨z,⟨⟨_,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem alive).trans bill),path⟩,bill,alive⟩,
    pc,GridArgs.physical hq call.path.frame out⟩

theorem withRows {o : ℕ} (B : Basis m n) (ho : 256 < o) (k : us.length = hotCount B c)
    (rows : Edge.TableAt s.mem o us.get) {z : State} (phys : GridArgs.Physical B c o s.mem z.mem) :
    GridArgs.hotRows n z.mem = us ∧
    GridArgs.coldRows n z.mem = ForestInput.prefixOf B (cold c n) 4 us := by
  have row := read_eq k rows
  have a := phys.original ho
  rw [row] at a
  exact ⟨a.whole,(a.both phys.result.counters).2⟩

theorem execute (full : LinearIndependent ℚ A.col) (hq : 0 < c.q) (ready : WalkGate.Input c A t x us s)
    (hu : us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S U) c 4).support)
    (site : Guest.Placed P s.pc (GridArgs.code s.pc)) :
    ∃ z, Local P s z (price c s.pc n (cvpBits A t).length) ∧ z.pc = s.pc+40 ∧
      StateAt c A t x us z := by
  obtain ⟨f,r,setup⟩ := ready
  obtain ⟨a,src⟩ := setup.initial
  have lo : 258 ≤ (output A x a) := by
    have high := ProjectRows.free_high src.layout
    exact (show 258 ≤ a.free from high).trans src.old
  have rank := (setup.saved 240 (by unfold MoveBank.tracked;decide)).trans src.head.rank
  have div := (setup.saved 251 (by unfold MoveBank.tracked;decide)).trans src.head.divisor
  have level := (setup.saved 231 (by unfold MoveBank.tracked;decide)).trans src.moveHeight
  have hk := count (S:=S) (U:=U) (c:=c) (replay A x n).basis hu
  have len : s.mem 105 = (hotCount (replay A x n).basis c:ℤ) :=
    (setup.saved 105 (by unfold MoveBank.tracked;decide)).trans
      (src.moveCount.trans (congrArg (fun w : ℕ => (w : ℤ)) hk))
  have base := (setup.saved 224 (by unfold MoveBank.tracked;decide)).trans src.movePtr
  have input : GridArgs.Input c n (GridArgs.height (replay A x n).basis) (output A x a) s.mem := ⟨rank,div,level,len,base⟩
  have size : GridArgs.height (replay A x n).basis ≤ upper n (cvpBits A t).length := (MoveLimits.bounds full t x c).2.1
  obtain ⟨z,act,pc,phys⟩ := charged (replay A x n).basis hq input size setup.live site
  have rows : Edge.TableAt s.mem (output A x a) us.get :=
    FlagBank.table src.moves lo src.room setup.old
  obtain ⟨all,short⟩ := withRows (replay A x n).basis ((by decide : 256 < 258).trans_le lo) hk rows (z:=z) phys
  exact ⟨z,act,pc,⟨a,f,r,s,src,setup,phys⟩,all,short,phys.result.counters,act.live,act.well setup.wf⟩

theorem StateAt.law (r : StateAt c A t x us s) (Z : Program) (T : ℕ → ℕ) :
    let B := (replay A x n).basis
    StreamGate.walk B t c Z T us =
      (FirstFold.seqP (GridArgs.turns B t s.mem (GridSolve.search B t c Z T))).map
        (CleanList.choose B t) := by
  intro B
  obtain ⟨_,_,_,_,_,_,data⟩ := r.previous
  rw [StreamGate.walk,← r.hot,data.rows.turns_eq _ _ r.counters]

#print axioms rate
#print axioms execute
#print axioms StateAt.law
end CVPRelease.RunArgs
