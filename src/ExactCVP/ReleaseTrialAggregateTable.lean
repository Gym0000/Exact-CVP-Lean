import ExactCVP.ReleaseTrialAggregateTableCost

/-!
# Real table construction from the two resident filtered axes

No cleanliness or monotonicity assumption is required. The table
witness gives both the library contract and the placed machine path.
-/
namespace CVPRelease.TrialAggregate

open CVP.Parameters (Schedule Cost cold hot)
open LinftySVP.Algorithm (Program State run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (WordsAt PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis Coeff cvpBits)
open Greedy (replay)
open TurnTable (accepted)
open FlagImage (Local)

variable {m n L X Y f : ℕ} {c : Schedule} {A B : Basis m n}
    {s z : State} {P S : Program} {U : Cost} {x : Greedy.Tapes n}
    {t : Fin m → ℚ} {us : List (Coeff n)}

/-- The input arrays lie before the write area. Their contents are the
actual filtered numerator/denominator pairs, with duplicates retained. -/
structure Source (c : Schedule) (A : Basis m n) (L X Y f : ℕ) (s : State) : Prop where
  high : 258 ≤ f
  live : s.halted = false
  args : TurnTable.Inputs X (lowCount A c) Y (highCount A c) (copies c n) s.mem
  free : s.mem 212 = (f : ℤ)
  bits : f.size ≤ FilterPrice.pointers c n L
  left : WordsAt s.mem X (GridRAM.pack (accepted A (cold c n)))
  right : WordsAt s.mem Y (GridRAM.pack (accepted A (hot c n)))
  lo : 257 ≤ X
  hi : 257 ≤ Y
  coldEnd : X + 2 * (accepted A (cold c n)).length ≤ f
  hotEnd : Y + 2 * (accepted A (hot c n)).length ≤ f

theorem source (ready : Positions.Ready c B t x us s) :
    ∃ X Y f, Source c (replay B x n).basis (cvpBits B t).length X Y f s := by
  obtain ⟨v,b,prior,old,stored⟩ := ready.previous
  obtain ⟨a,g,_,layout,_,_,eq,_,_⟩ := Positions.before prior
  have bh : 258 ≤ b := by
    rw [eq,Int.natCast_inj] at old
    have low := layout.cacheHigh
    rw [← old,RawCache.dest,CacheRAM.cells]
    omega
  let A := (replay B x n).basis
  let Y := GridSwitch.upperBase A c b
  let f := GridSwitch.next A c b
  have mid : b + 2*(accepted A (cold c n)).length = Y := rfl
  have endAt : Y + 2*(accepted A (hot c n)).length = f := rfl
  have bound := ready.bound
  rw [stored.cursor, Int.toNat_natCast] at bound
  refine ⟨b,Y,f,by omega, ready.live,
    ⟨stored.coldBase,?_,stored.hotBase,?_,stored.counters.trials⟩,
    stored.cursor,bound,stored.coldWords,stored.hotWords,by omega,by omega,mid.le.trans (by omega),endAt.le⟩
  · rw [lowCount, ← TurnTable.accepted_length]
    exact stored.coldCount
  · rw [highCount, ← TurnTable.accepted_length]
    exact stored.hotCount

structure Built (c : Schedule) (A : Basis m n) (L : ℕ) (P : Program) (s z : State)
    (X Y f : ℕ) : Prop where
  src : Source c A L X Y f s
  placed : TurnTable.Placed P s z X (lowCount A c) Y (highCount A c) (copies c n) f
  left : WordsAt z.mem X (GridRAM.pack (accepted A (cold c n)))
  right : WordsAt z.mem Y (GridRAM.pack (accepted A (hot c n)))
  fuel : TurnTable.ticks (lowCount A c) (highCount A c) (copies c n) ≤ tablePrice c s.pc n L
  path : Local P s z (tablePrice c s.pc n L)
  start : (cursor .main z).size ≤ initial c n L
  cap : Covered c n L (TurnTable.read z.mem)

theorem Source.build (src : Source c A L X Y f s) (g : InputBounds.GridBounds A L)
    (here : At P s.pc (TurnTable.code s.pc)) :
    ∃ z, Built c A L P s z X Y f := by
  obtain ⟨z,p,law,_,live,time,_⟩ := TurnTable.placed_run src.high src.args src.free src.live here
  have le := tablePrice_le g ((Nat.le_add_right ..).trans src.coldEnd)
    ((Nat.le_add_right ..).trans src.hotEnd) src.bits s.pc
  refine ⟨z,src,p,?_,?_,ticks_le g c s.pc,⟨⟨_,ticks_le g c s.pc,law⟩,
    time.trans (Nat.add_le_add_left le _),live⟩,?_,covered g p.out⟩
  · exact (TurnTable.Resident.before src.left src.lo src.coldEnd).keep p.path.frame
  · exact (TurnTable.Resident.before src.right src.hi src.hotEnd).keep p.path.frame
  · rw [cursor,p.out.next,Int.toNat_natCast]
    exact initial_le g src.bits

theorem Built.library (h : Built c A L P s z X Y f) :
    let a := lowCount A c
    let b := highCount A c
    let N := copies c n
    let E := TurnTable.writes f (TurnTable.count a b N)
    let k := TurnTable.ticks a b N
    Runs (TurnTable.window X a Y b N f) TurnTable.text s.mem k E (TurnTable.Result X a Y b N f) ∧
    PrefixIn TurnTable.text s.mem k E ∧ SameOutside E s.mem z.mem ∧
    (∀ j ≤ k, ∀ v ∈ (run P j s).support,
      SameOutside E s.mem v.mem ∧ v.time ≤ s.time + tablePrice c s.pc n L) ∧
    (∀ extra, run P (k+extra) s = run P extra z) := by
  intro a b N E k
  have p := h.placed
  refine ⟨p.path.runs p.out,p.path.writes,p.path.frame,?_,p.resume⟩
  intro j hj v hv
  obtain ⟨w,hw⟩ := (run P (k-j) v).support_nonempty
  have reach : w ∈ (run P k s).support := by
    rw [← Nat.add_sub_of_le hj,run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨v,hv,hw⟩
  rw [show run P k s = PMF.pure z from p.law,PMF.mem_support_pure_iff] at reach
  subst w
  exact ⟨(p.prefix_at h.src.high hj hv).2.1,(LinkRate.run_time_le hw).trans h.path.time⟩

theorem build (full : LinearIndependent ℚ B.col)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support)
    (ready : Positions.Ready c B t x us s) (here : At P s.pc (TurnTable.code s.pc)) :
    ∃ z X Y f, Built c (replay B x n).basis (cvpBits B t).length P s z X Y f := by
  obtain ⟨X,Y,f,data⟩ := source ready
  obtain ⟨z,ok⟩ := data.build (replay_grid full t hx) here
  exact ⟨z,X,Y,f,ok⟩

#print axioms TurnTable.text
#print axioms TurnTable.code
#print axioms source
#print axioms Source.build
#print axioms Built.library
#print axioms build

end CVPRelease.TrialAggregate
