import ExactCVP.ReleaseRectEnvelopeCost

/-!
# Returning from a paid rectangle

The balance before a call is Q.  The caller may reserve the 66 words
between F and the array frontier in the raw setup descriptor.  All
certificates below keep the actual PMF, including fallback outcomes.
-/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Schedule Fits)
open LinftySVP.Algorithm (Program State WellFormed bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open CVPRelease.Flow (Exit Segment)
open RectSetup (Bank Complete Raw Result)
open RecoverRows (Answer)
open Spec (Coeff)

variable {n m a b v q g w P U K base F Q d next : ℕ} {c : Schedule}
  {p : Bank} {H Z : Program} {s : State} {T : ℕ → ℕ} {ρ δ : ℝ}
  {C : Twice.Cleared m n} {R : Twice.Tables n a b v} {D : RecoverRows.Arrays n a b q}
  {h : Coeff n} {ν : PMF (Exit (Answer a b v n))}

/-- A prefix may already have spent part of its balance on other work.
Only the unused balance and the original address are needed here. -/
structure Cursor (c : Schedule) (n m g w U base Q F : ℕ) : Prop where
  start : base.size ≤ U
  credit : Q ≤ Meter.limit c n
  bound : F ≤ base + (Meter.limit c n - Q) * capacity c n m g w

theorem Cursor.initial (start : base.size ≤ U) (credit : Q ≤ Meter.limit c n) :
    Cursor c n m g w U base Q base :=
  ⟨start, credit, Nat.le_add_right ..⟩

theorem Cursor.bits (cur : Cursor c n m g w U base Q F) :
    F.size ≤ cursorBits c n m g w U :=
  cursor_le cur.start (cur.bound.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _))

theorem Cursor.entry (cur : Cursor c n m g w U base Q F) (pos : 0 < Q)
    (reserve : p.free ≤ F + 66) : p.free.size ≤ cursorBits c n m g w U :=
  entry_le cur.start (Nat.sub_lt (pos.trans_le cur.credit) pos) cur.bound reserve

theorem Cursor.advance (cur : Cursor c n m g w U base Q F) (pos : 0 < d)
    (ok : d ≤ Q) (step : next ≤ F + capacity c n m g w) :
    Cursor c n m g w U base (Q-d) next := by
  have h := cur.credit
  have le : Meter.limit c n - Q + 1 ≤ Meter.limit c n - (Q-d) := by omega
  have room := Nat.mul_le_mul_right (capacity c n m g w) le
  rw [Nat.succ_mul] at room
  have := cur.bound
  exact ⟨cur.start, by omega, by omega⟩

/-- The single-visit bound includes the one tick and time unit reserved
by `Complete.charge` for a possible halt. -/
def price (c : Schedule) (K : ℕ) (Z : Program) (n m g w P U v a b : ℕ) :=
  (1 + debit c n v a b) * Unit c K Z n m g w P U

theorem price_eq (c : Schedule) (K : ℕ) (Z : Program) (n m g w P U v a b : ℕ) :
    price c K Z n m g w P U v a b =
      (1 + Meter.tile c n * TileCount.volume n v (a,b)) * Unit c K Z n m g w P U := rfl

theorem price_le (pos : 0 < debit c n v a b) (K : ℕ) (Z : Program) (m g w P U : ℕ) :
    price c K Z n m g w P U v a b ≤ debit c n v a b * (2 * Unit c K Z n m g w P U) := by
  rw [price, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/-- What a continuation gets from every return, independently of the
value of word 141. Word 111 holds the next cursor. -/
structure Returned (c : Schedule) (m g w U base Q F cost : ℕ)
    (Z : Program) (p : Bank) (C : Twice.Cleared m n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b v) (h : Coeff n) (s : State) (y : Exit (Answer a b v n)) : Prop where
  result : Result Z p C D R h s y
  ticks : y.ticks + 1 ≤ cost
  time : y.state.time + 1 ≤ s.time + cost
  peak : y.state.peak ≤ s.peak + 2 * (y.state.time - s.time)
  stored : ∀ j : Fin n, bits (y.state.mem (p.free + j.val)) ≤ w + 2
  tail : ∃ next : ℕ, y.state.mem 111 = (next : ℤ) ∧ F ≤ p.free ∧ p.free + n ≤ next ∧
    next ≤ F + capacity c n m g w ∧ Guest.Clean next y.state.mem ∧
    SameOutside (RectSetup.changes p next) s.mem y.state.mem ∧
    Cursor c n m g w U base (Q - debit c n v a b) next ∧ next.size ≤ cursorBits c n m g w U

/-- A placed search and recovery at the uniform per-rectangle price. -/
structure Paid (H Z : Program) (T : ℕ → ℕ) (c : Schedule) (K g w P U base Q F : ℕ)
    (p : Bank) (C : Twice.Cleared m n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b v) (h : Coeff n) (s : State)
    (ν : PMF (Exit (Answer a b v n))) : Prop where
  complete : Complete H Z T c K p C D R h s ν
  limit : RectSetup.limit c K Z s.pc p C D R h ≤ price c K Z n m g w P U v a b
  physical : Segment H s (price c K Z n m g w P U v a b) ν
  all : ∀ y ∈ ν.support, Returned c m g w U base Q F (price c K Z n m g w P U v a b)
    Z p C D R h s y

theorem enclose (e : Complete H Z T c K p C D R h s ν)
    (counts : Counts c n a b v q) (data : C.Bounded g) (words : RecoverRows.Width D R h w)
    (site : s.pc.size ≤ P) (cur : Cursor c n m g w U base Q F)
    (lo : F ≤ p.free) (reserve : p.free ≤ F+66) (ok : debit c n v a b ≤ Q) :
    Paid H Z T c K g w P U base Q F p C D R h s ν := by
  have pos := debit_pos c n R.hu R.hv R.hw
  have free := cur.entry (pos.trans_le ok) reserve
  have ids : RecoverRows.Represents D R := by
    obtain ⟨_, _, setup, _, _⟩ := e.traced
    exact setup.input.represents
  have bound : RectSetup.limit c K Z s.pc p C D R h ≤ price c K Z n m g w P U v a b :=
    limit_le counts data words ids site free K Z
  have ticks := e.charge.1.trans bound
  have time := e.charge.2.trans bound
  refine ⟨e, bound, e.physical.weaken (Nat.le_of_succ_le ticks), ?_⟩
  intro y hy
  have out := e.result y hy
  obtain ⟨j, ptr, low, step, clean, frame⟩ := frontier out counts data words ids reserve
  have advance := cur.advance pos ok step
  refine ⟨out, (Nat.add_le_add_right (e.physical.bounded _ hy) 1).trans ticks,
    ?_, (e.paid y hy).2, fun i => (out.stored i).2.trans
      (Nat.add_le_add_right (coeffWidth_le words) 2),
    ⟨j, ptr, lo, low, step, clean, frame, advance, advance.bits⟩⟩
  exact ((Nat.add_le_add_right (e.paid y hy).1 1).trans_eq (Nat.add_assoc ..)).trans
    (Nat.add_le_add_left time _)

/-- No success event, typical running time, or monotonicity of the
solver clock is assumed. All physical paths use the given host. -/
theorem execute (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ))
    (input : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (RectSetup.program s.pc Z))
    (counts : Counts c n a b v q) (data : C.Bounded g) (words : RecoverRows.Width D R h w)
    (site : s.pc.size ≤ P) (cur : Cursor c n m g w U base Q F)
    (lo : F ≤ p.free) (reserve : p.free ≤ F+66) (ok : debit c n v a b ≤ Q) :
    ∃ ν, Paid H Z T c K g w P U base Q F p C D R h s ν := by
  obtain ⟨μ, e⟩ := RectSetup.execute fit calls rate input live well here
  exact ⟨μ, enclose e counts data words site cur lo reserve ok⟩

/-- The ordinary producer's signed input contract suffices even though
it does not constrain any guest answer or computed edge. -/
theorem from_group_bounds (bounds : GroupBuild.Bounds w C D.X R.other h) :
    C.Bounded w ∧ RecoverRows.Width D R h w :=
  ⟨⟨bounds.matrix, bounds.first, bounds.second⟩, ⟨bounds.rows, bounds.other, bounds.shift⟩⟩

theorem Paid.halt (paid : Paid H Z T c K g w P U base Q F p C D R h s ν)
    (stop : H[s.pc+(RectSetup.program s.pc Z).length]? = some .halt) :
    LinftySVP.Algorithm.run H (price c K Z n m g w P U v a b) s = ν.map Rectangle.halted :=
  paid.complete.halt stop paid.limit

#print axioms RectSetup.text
#print axioms RectSetup.program
#print axioms price
#print axioms Cursor.initial
#print axioms Cursor.bits
#print axioms Cursor.entry
#print axioms Cursor.advance
#print axioms price_eq
#print axioms price_le
#print axioms enclose
#print axioms execute
#print axioms from_group_bounds
#print axioms Paid.halt

end CVPRelease.RectEnvelope
