import ExactCVP.ReleaseRoundArenaCursors

/-!
# The search after the second list return

The allowance is for the maximum of the sparse and dense endpoints.
Neither the branch bit nor any candidate or success event is a premise.
The guard may be split between saving words before entry and work after
return. Only a saved copy in the protected high prefix is used for 257.
-/
namespace CVPRelease.RoundArena

open RoundImage (Core)
open Spec (cvpBits Coeff)
open LinftySVP.Algorithm (Program Memory State bits)
open OrientFork (Request)
open OrientLink (limit)
open JoinEnvelope (warmSize)

variable {m n L F g h i j : ℕ} {p : Plan} {r : Core m n} {rs : List TurnTable.Request}
    {q : Request m n} {v : Memory} {s y : State} {Z : Program} {row : Coeff n}

/-- These are bounds on the score wire and the two actual input lists.
The row bound needed by OrientRate follows from the wire itself. -/
structure Data (p : Plan) (L : ℕ) (r : Core m n) (q : Request m n) : Prop where
  wire : (cvpBits q.B q.t).length ≤ p.B n L
  rows : OrientFork.Width q (p.B n L)
  left : q.u ≤ warmSize r.c n L
  right : q.v ≤ warmSize r.c n L

theorem Data.inputs (d : Data p L r q) :
    OrientRate.Inputs q (p.B n L) (warmSize r.c n L) :=
  ⟨(Wire.cvpBits_rows_le_length q.B q.t).trans d.wire, d.wire,
    max_le (OrientRate.listBits_le d.rows.left) (OrientRate.listBits_le d.rows.right),
    d.left,d.right⟩

/-- Use the original scorer, even if the two list builders used shifted targets. -/
theorem data_of_score (wire : (cvpBits r.B r.t).length ≤ p.B n L)
    (basis : q.B = r.B) (target : q.t = r.t)
    (left : ∀ x ∈ q.xs, Edge.Fits (p.B n L) x)
    (right : ∀ x ∈ q.ys, Edge.Fits (p.B n L) x)
    (xs : q.u ≤ warmSize r.c n L) (ys : q.v ≤ warmSize r.c n L) :
    Data p L r q :=
  ⟨by rw [basis,target]; exact wire,⟨left,right⟩,xs,ys⟩

structure Search (p : Plan) (L : ℕ) (r : Core m n) (rs : List TurnTable.Request)
    (F h : ℕ) (q : Request m n) : Prop where
  final : Final p L r rs F h
  padding : Advances h guard q.F
  inputs : OrientRate.Inputs q (p.B n L) (warmSize r.c n L)
  grant : Paired p L r rs F q.F (q.F + OrientRate.G r.c p.B n L)
  used : Paired p L r rs F q.F (limit q)
  tail : Paired p L r rs F (limit q) (limit q + (h+guard-q.F))

/-- The same proof covers no spill, a single saved parent, and all four
guard cells in front of the search. -/
theorem Final.search (w : Final p L r rs F h) (pad : Advances h guard q.F)
    (d : OrientRate.Inputs q (p.B n L) (warmSize r.c n L)) : Search p L r rs F h q := by
  have add : limit q ≤ q.F + OrientRate.G r.c p.B n L := d.space
  have lo : q.F ≤ limit q := (Nat.le_add_right q.F 17).trans (OrientRate.free_limit q)
  have low := pad.1
  have high := pad.2
  exact ⟨w,pad,d,w.area.sub low (Nat.le_add_right ..) (Nat.add_le_add_right high _),
    w.area.sub low lo (add.trans (Nat.add_le_add_right high _)),
    w.area.sub (low.trans lo) (Nat.le_add_right ..) (by omega)⟩

theorem Warm.search (w : Warm p L r rs F)
    (one : Advances (firstBase F m n) (p.hot n L) g)
    (two : Advances (secondBase g) (p.hot n L) h)
    (pad : Advances h guard q.F) (d : Data p L r q) : Search p L r rs F h q :=
  ((w.second g one).finish h two).search pad d.inputs

namespace Search
variable (w : Search p L r rs F h q)
include w

theorem entry : Inside p L r rs F r.growth.trial q.F := w.used.left

theorem limit_inside : Inside p L r rs F r.growth.trial (limit q) := w.used.right

/-- Both branch endpoints fit simultaneously, as does every possible
second dense cursor, irrespective of which arm actually executes. -/
theorem branches :
    Paired p L r rs F q.F q.ceiling ∧
    Paired p L r rs F q.F (OrderPair.cap (OrientLink.data q) (OrientLink.width q)+n) ∧
    Paired p L r rs F (OrderFrame.free (OrientLink.data q).F)
      (OrderPair.cut (OrientLink.data q) (OrientLink.width q)) := by
  have first : q.F ≤ OrderFrame.free (OrientLink.data q).F := Nat.le_add_right q.F 17
  have chain := (OrientRate.free_cut q).trans (OrientRate.cut_cap q)
  exact ⟨w.used.sub le_rfl (by unfold Request.ceiling; omega) (le_max_left ..),
    w.used.sub le_rfl (first.trans (chain.trans (Nat.le_add_right ..))) (le_max_right ..),
    w.used.sub first (OrientRate.free_cut q)
      ((OrientRate.cut_cap q).trans (OrientRate.cap_limit q))⟩

/-- All five raw pointers and the incoming address are read at the search
entry. A previous value of the same register is irrelevant. -/
theorem ports (raw : OrientFork.Raw q v) :
    ∀ i, 126 ≤ i → i ≤ 131 → bits (v i) ≤ p.width r.c n L := by
  have reg := raw.regs
  have fit {i j d : ℕ} (eq : v i = (j:ℤ)) (le : j+d ≤ q.F) :
      bits (v i) ≤ p.width r.c n L := by
    rw [eq,Setup.bits_nat]
    exact w.entry.address (Nat.le_of_add_right_le le)
  intro i lo hi
  interval_cases i
  · exact fit reg.x raw.layout.left.last
  · exact fit reg.y raw.layout.right.last
  · exact fit reg.shift raw.layout.shift.last
  · exact (w.entry.port reg.free).2
  · exact fit reg.matrix raw.layout.matrix.last
  · exact fit reg.target raw.layout.target.last

theorem returned (out : OrientLink.Return q Z s row y) :
    Inside p L r rs F r.growth.trial (y.mem 225).toNat ∧
    (y.mem 217).toNat+n+r.charge rs ≤ r.top ∧
    (y.mem 217).toNat.size ≤ p.width r.c n L ∧
    (y.mem 225).toNat+(h+guard-q.F)+r.charge rs ≤ r.top := by
  have endAt := out.room
  have hi := out.high
  have grant := w.tail.remaining
  have cur := w.used.point out.low hi
  exact ⟨cur,(Nat.add_le_add_right endAt _).trans cur.remaining,
    cur.address (Nat.le_of_add_right_le endAt),by omega⟩

/-- The guard is high memory. If the caller has put the old link in a
guard slot, it is still there at the real return, even if 257 was clobbered. -/
theorem saved_link (out : OrientLink.Return q Z s row y)
    (slot : h ≤ i) (before : i < q.F) (saved : s.mem i = v 257) : y.mem i = v 257 := by
  have high := w.final.reached.high.trans (w.final.reached.start.trans slot)
  exact (out.frame.high i high before).trans saved

end Search

#print axioms Data.inputs
#print axioms Final.search
#print axioms Warm.search
#print axioms Search.branches
#print axioms Search.ports
#print axioms Search.returned
#print axioms Search.saved_link

end CVPRelease.RoundArena
