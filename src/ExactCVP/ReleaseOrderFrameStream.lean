import ExactCVP.ReleaseOrderFrameRows

/-! # Correctness of the physical two-descriptor stream -/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Spec (Coeff)
open ScoreFold (StreamAt value attach)

/-- The four endpoints of the two calls and the final memory, in time order.
The initial save and the two publications will be realized by fixed code. -/
structure History (F f g w v : ℕ) (m a b c d t : Memory) {n : ℕ}
    (x y : Option (Coeff n)) : Prop where
  start : Ready F (free F) m a
  first : Completed (free F) f w a b x
  between : Published .first F f m b c
  second : Completed f g v c d y
  finish : Published .second F g m d t

variable {F f g w v r n : ℕ} {m a b c d t : Memory} {x y : Option (Coeff n)} {W : Window}

namespace History

variable (h : History F f g w v m a b c d t x y)
include h

/-- The first descriptor survives the second order and final publication. -/
theorem left : PairAt F b t := by
  have lo := h.start.high
  have hi : F+17 ≤ f := h.first.growth
  have keep (j : ℕ) (low : F ≤ j) (high : j < F+2) : t j = c j :=
    (h.finish.outside _ (by omega) (.inl high)).trans (h.second.prior _ (by omega) (by omega))
  exact ⟨(keep F le_rfl (by omega)).trans h.between.pair.tag,
    (keep (F+1) (by omega) (by omega)).trans h.between.pair.ptr⟩

theorem right : PairAt (F+2) d t := h.finish.pair

theorem rows (ok : Compatible F b d x y) : Intact b t x ∧ Intact d t y := by
  have kept := h.between.preserve h.first h.first.intact ok.first
  have carried := h.first.preserve kept h.second
  exact ⟨h.finish.preserve h.first carried ok.later,
    h.finish.preserve h.second h.second.intact ok.second⟩

/-- Compatibility is necessary as well as sufficient. Neither a nonempty
row nor a fresh row allocation is assumed. -/
theorem stream_iff (hi : g ≤ W.hi) (wide : max w v ≤ r) :
    StreamAt W r t F [reply b x, reply d y] ↔ Compatible F b d x y := by
  constructor
  · intro stream
    have first := intact_of_slot stream.head
    have second := intact_of_slot stream.tail.head
    exact ⟨first.agrees h.left, first.agrees h.right, second.agrees h.right⟩
  · intro ok
    obtain ⟨one, two⟩ := h.rows ok
    have lo := h.start.high
    have endAt : F+17 ≤ g := h.finish.space
    exact ⟨by omega, by change F+4 ≤ W.hi; omega,
      h.first.slot h.left one (h.second.growth.trans hi) ((le_max_left ..).trans wide),
      h.second.slot h.right two hi ((le_max_right ..).trans wide), trivial⟩

end History

/-- Caller-facing result. The two source memories are the actual hash exits.
Widths may be widened to accommodate the other inputs of a score client. -/
structure Delivered (F g w : ℕ) (m b d t : Memory) {n : ℕ}
    (x y : Option (Coeff n)) : Prop extends Stack F m t where
  bank : ∀ i, Caller i → t i = m i
  addr : t 222 = (F : ℤ)
  cursor : t 225 = (g : ℤ)
  clean : Guest.Clean g t
  left : PairAt F b t
  right : PairAt (F+2) d t
  readFirst : GroupEngine.read n b = x
  readSecond : GroupEngine.read n d = y
  stream : ∀ {W : Window} {r : ℕ}, g ≤ W.hi → w ≤ r →
    StreamAt W r t F [reply b x, reply d y]

theorem History.deliver (h : History F f g w v m a b c d t x y)
    (ok : Compatible F b d x y) : Delivered F g (max w v) m b d t x y :=
  ⟨h.finish.toStack, h.finish.restored, h.finish.base, h.finish.port, h.finish.clean,
    h.left, h.right, h.first.read, h.second.read, fun hi wide => (h.stream_iff hi wide).mpr ok⟩

namespace Delivered

variable (h : Delivered F g w m b d t x y)
include h

theorem restored : (∀ i, 120 ≤ i → i ≤ 131 → t i = m i) ∧
    t 212 = m 212 ∧ t 129 = (F : ℤ) ∧ t 257 = (F : ℤ) :=
  ⟨fun i lo hi => h.bank i (.inl ⟨lo, hi⟩), h.bank _ (.inr rfl),
    (h.bank _ (.inl ⟨by decide, by decide⟩)).trans h.origin, h.link⟩

theorem values : value (reply b x) = x ∧ value (reply d y) = y ∧
    ScoreFold.replies [reply b x, reply d y] = [GroupEngine.read n b, GroupEngine.read n d] := by
  refine ⟨value_reply .., value_reply .., ?_⟩
  simp only [ScoreFold.replies, List.map_cons, List.map_nil, value_reply, h.readFirst, h.readSecond]

theorem descriptors (hi : g ≤ W.hi) (wide : w ≤ r) :
    StreamAt W r t F (attach t F [x,y]) := by
  rw [attach_pair h.left h.right]
  exact h.stream hi wide

/-- The tight score window works at any ambient dimension. -/
theorem score (k : ℕ) :
    StreamAt (ScoreRAM.window g w k n) w t F (attach t F [x,y]) ∧
    ScoreFold.replies (attach t F [x,y]) = [x,y] :=
  ⟨h.descriptors le_rfl le_rfl, ScoreFold.replies_attach ..⟩

theorem ports :
    t F = b 183 ∧ t (F+1) = b 184 ∧ t (F+2) = d 183 ∧ t (F+3) = d 184 ∧
      t 222 = (F : ℤ) ∧ t 225 = (g : ℤ) :=
  ⟨h.left.tag, h.left.ptr, h.right.tag, h.right.ptr, h.addr, h.cursor⟩

end Delivered

#print axioms History.left
#print axioms History.right
#print axioms History.rows
#print axioms History.stream_iff
#print axioms History.deliver
#print axioms Delivered.restored
#print axioms Delivered.values
#print axioms Delivered.descriptors
#print axioms Delivered.score
#print axioms Delivered.ports

end CVPRelease.OrderFrame
