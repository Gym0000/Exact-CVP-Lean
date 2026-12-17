import ExactCVP.ReleaseTrialAggregateBoundary

/-!
# A decreasing and then increasing cursor on the physical machine

Split one execution of the zero-cold table builder after twelve steps.
This tests the path accounting in isolation on the two charges for a
singleton list. It makes no assertion about implementing a search law.
-/
namespace CVPRelease.TrialAggregate.Boundary

open LinftySVP.Algorithm (Program State run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside)
open TurnTable (fallback)
open CVP.Parameters (Schedule Cost)
open CVPRelease.Flow (Exit)

def switching (rs : List TurnTable.Request) : Port :=
  if rs.isEmpty then .scratch else .main

def twoCharges (f cost : ℕ) : Policy where
  alloc := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => f+3⟩
  price := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => cost, fun _ _ => cost⟩
  offset := fun _ _ => 0
  d := 2
  e := 3

theorem factor_pos (s d a : ℕ) : 0 < factor s d a :=
  Nat.pow_pos (Nat.succ_pos _)

theorem switching_path {P : Program} {s : State} {X Y b N f : ℕ}
    (high : 258 ≤ f) (args : TurnTable.Inputs X 0 Y b N s.mem)
    (free : s.mem 212 = (f:ℤ)) (lower : (s.mem 225).toNat < f)
    (live : s.halted = false) (site : At P s.pc (TurnTable.code s.pc)) :
    let cost := TurnTable.timeBudget 1 (TurnTable.inputBits X 0 Y b N f) s.pc.size
    ∃ y z, TurnTable.Placed P s z X 0 Y b N f ∧
      y ∈ (run P 12 s).support ∧ z ∈ (run P 12 y).support ∧
      SameOutside (TurnTable.writes f 1) s.mem y.mem ∧
      cursor .scratch y < cursor .main s ∧ cursor .main s < cursor .main z ∧
      ∀ n L, History P (twoCharges f cost) n L switching .main (TurnTable.read z.mem) s
        (Exit.mk () z 24) := by
  intro cost
  obtain ⟨z,path,law,_,_,time,_⟩ := TurnTable.placed_run high args free live site
  have ticks : TurnTable.ticks 0 b N = 12 + 12 := by simp [TurnTable.ticks_eq]
  have card : TurnTable.count 0 b N = 1 := by simp [TurnTable.count]
  rw [card] at time
  have reach : z ∈ (run P (TurnTable.ticks 0 b N) s).support := by
    rw [law,PMF.mem_support_pure_iff]
  rw [ticks,run_add,PMF.mem_support_bind_iff] at reach
  obtain ⟨y,first,second⟩ := reach
  obtain ⟨_,frame,kept,paid⟩ := path.prefix_at high (by rw [ticks]; decide : 12 ≤ _) first
  rw [card] at frame paid
  have start : cursor .main s = f := by rw [cursor,free,Int.toNat_natCast]
  have middle : cursor .scratch y < f := by rw [cursor,kept.saved 225 (by decide)]; exact lower
  have final : cursor .main z = f+3 := by rw [cursor,path.out.next,card,Int.toNat_natCast]
  refine ⟨y,z,path,first,second,frame,middle.trans_eq start.symm,by omega,?_⟩
  intro n L
  rw [path.out.read_eq,TurnTable.no_cold]
  let q := twoCharges f cost
  have enough (F : ℕ) : cost ≤ charge q n L cost F :=
    Nat.le_mul_of_pos_right _ (factor_pos ..)
  have twelve : 12 ≤ cost := by
    unfold cost TurnTable.timeBudget
    dsimp only
    exact (by decide : 12 ≤ 20*(1+1)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have left : Step P q n L s y (cursor .main s) (cursor .scratch y) 12 0 cost :=
    ⟨first,by omega,twelve.trans (enough _),paid.trans (Nat.add_le_add_left (enough _) _)⟩
  have right : Step P q n L y z (cursor .scratch y) (cursor .main z) 12 (f+3) cost := by
    have grow : f+3 ≤ allocation q n L (f+3) (cursor .scratch y) :=
      Nat.le_mul_of_pos_right _ (factor_pos ..)
    exact ⟨second,by omega,twelve.trans (enough _),
      time.trans (Nat.add_le_add (LinkRate.run_time_le first) (enough _))⟩
  exact History.cons (x := Exit.mk () y 12) (y := Exit.mk () z 12)
    left (History.close right)

#print axioms switching
#print axioms twoCharges
#print axioms factor_pos
#print axioms switching_path

end CVPRelease.TrialAggregate.Boundary
