import ExactCVP.ReleaseRectEnvelopeRun

/-!
# Pathwise accounting for finite sequences of actual rectangles

A visit records a supported outcome of the concrete segment. Consecutive
visits may differ in all four counts, the data, placement, and the outcome
of every oracle call. Only the cursor is threaded here. Intervening caller
instructions have their own time account.
-/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (SameOutside)
open RectSetup (Bank Complete)
open CVPRelease.Flow (Exit)

/-- Proof data for one realized call. There is no price, credit, or
bound on computed rows amongst the hypotheses of this record. -/
structure Visit (H Z : Program) (T : ℕ → ℕ) (c : Schedule) (K n m g w P : ℕ) where
  a : ℕ
  b : ℕ
  v : ℕ
  q : ℕ
  p : Bank
  C : Twice.Cleared m n
  D : RecoverRows.Arrays n a b q
  R : Twice.Tables n a b v
  h : Spec.Coeff n
  s : State
  ν : PMF (Exit (RecoverRows.Answer a b v n))
  y : Exit (RecoverRows.Answer a b v n)
  complete : Complete H Z T c K p C D R h s ν
  branch : y ∈ ν.support
  counts : Counts c n a b v q
  data : C.Bounded g
  words : RecoverRows.Width D R h w
  site : s.pc.size ≤ P

variable {H Z : Program} {T : ℕ → ℕ} {c : Schedule} {K n m g w P U base Q F last : ℕ}
  {xs : List (Visit H Z T c K n m g w P)}

namespace Visit

variable (x : Visit H Z T c K n m g w P)

def amount := debit c n x.v x.a x.b

def bill := RectSetup.limit c K Z x.s.pc x.p x.C x.D x.R x.h

def ticks := x.y.ticks

def elapsed := x.y.state.time - x.s.time

def peakGrowth := x.y.state.peak - x.s.peak

/-- Read back the actual pointer, without choosing a larger clean address. -/
def next := (x.y.state.mem 111).toNat

theorem positive : 0 < x.amount := debit_pos c n x.R.hu x.R.hv x.R.hw

theorem paid : x.ticks + 1 ≤ x.bill ∧ x.elapsed + 1 ≤ x.bill ∧
    x.peakGrowth ≤ 2 * x.elapsed := by
  obtain ⟨ht, hp⟩ := x.complete.paid x.y x.branch
  obtain ⟨ticks, time⟩ := x.complete.charge
  have h := x.complete.physical.bounded x.y x.branch
  unfold Visit.ticks bill RectSetup.limit elapsed peakGrowth
  exact ⟨(Nat.add_le_add_right h _).trans ticks,
    (Nat.add_le_add_right (Nat.sub_le_iff_le_add'.mpr ht) _).trans time,
    Nat.sub_le_iff_le_add'.mpr hp⟩

/-- All visits, including the first and last, satisfy these same bounds. -/
structure Within (U : ℕ) : Prop where
  limit : x.bill ≤ (1+x.amount) * Unit c K Z n m g w P U
  entry : x.p.free.size ≤ cursorBits c n m g w U
  pointer : x.y.state.mem 111 = (x.next : ℤ)
  low : x.p.free+n ≤ x.next
  high : x.next.size ≤ cursorBits c n m g w U
  clean : Guest.Clean x.next x.y.state.mem
  frame : SameOutside (RectSetup.changes x.p x.next) x.s.mem x.y.state.mem
  result : RectSetup.Result Z x.p x.C x.D x.R x.h x.s x.y

theorem step (cur : Cursor c n m g w U base Q F)
    (lo : F ≤ x.p.free) (reserve : x.p.free ≤ F+66) (ok : x.amount ≤ Q) :
    x.Within U ∧ x.next ≤ F + capacity c n m g w ∧
      Cursor c n m g w U base (Q - x.amount) x.next := by
  have account := enclose x.complete x.counts x.data x.words x.site cur lo reserve ok
  have out := account.all x.y x.branch
  obtain ⟨j, ptr, _, low, step, clean, frame, nextCur, bits⟩ := out.tail
  have eq : x.next = j := by rw [next, ptr, Int.toNat_natCast]
  subst j
  exact ⟨⟨account.limit, cur.entry (x.positive.trans_le ok) reserve, ptr, low, bits,
    clean, frame, out.result⟩, step, nextCur⟩

end Visit

/-- Cursor continuity, allowing the initial caller reservation at every
visit. No hypothesis restricts the distance to a fixed global address. -/
inductive Chain : ℕ → List (Visit H Z T c K n m g w P) → ℕ → Prop
  | nil (F : ℕ) : Chain F [] F
  | cons {F last : ℕ} {x : Visit H Z T c K n m g w P} {xs}
      (lo : F ≤ x.p.free) (reserve : x.p.free ≤ F + 66)
      (tail : Chain x.next xs last) : Chain F (x::xs) last

/-- Sum of the actual online debits, with multiplicities. -/
def spent (xs : List (Visit H Z T c K n m g w P)) := (xs.map Visit.amount).sum

theorem spent_cons (x : Visit H Z T c K n m g w P) (xs) :
    spent (x::xs) = x.amount + spent xs := rfl

theorem length_le (xs : List (Visit H Z T c K n m g w P)) : xs.length ≤ spent xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.length_cons, spent_cons, Nat.add_comm]
    exact Nat.add_le_add x.positive ih

/-- The exact sum of limits pays for one spare tick and one spare time
unit at each visit, on the chosen paths. -/
theorem actual (xs : List (Visit H Z T c K n m g w P)) :
    (xs.map Visit.ticks).sum + xs.length ≤ (xs.map Visit.bill).sum ∧
    (xs.map Visit.elapsed).sum + xs.length ≤ (xs.map Visit.bill).sum ∧
    (xs.map Visit.peakGrowth).sum ≤ 2 * (xs.map Visit.elapsed).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨_, _, _⟩ := x.paid
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The account is inductive in the remaining balance. It works for a
proper paid prefix even if the next debit is unaffordable. -/
theorem iterate (cur : Cursor c n m g w U base Q F) (path : Chain F xs last)
    (ok : spent xs ≤ Q) :
    (∀ x ∈ xs, x.Within U) ∧
    (xs.map Visit.bill).sum ≤ (xs.length + spent xs) * Unit c K Z n m g w P U ∧
    F ≤ last ∧ last ≤ F + xs.length * capacity c n m g w ∧
    Cursor c n m g w U base (Q - spent xs) last := by
  induction path generalizing Q with
  | nil =>
    refine ⟨by simp, by simp, le_rfl, by simp, ?_⟩
    simpa only [spent, List.map_nil, List.sum_nil, Nat.sub_zero] using cur
  | @cons F last x xs lo reserve _ ih =>
    rw [spent_cons] at ok
    obtain ⟨hx, inc, move⟩ := x.step cur lo reserve (by omega)
    obtain ⟨all, cost, prev, bound, done⟩ := ih move (by omega)
    refine ⟨List.forall_mem_cons.mpr ⟨hx, all⟩, ?_, lo.trans ((Nat.le_add_right ..).trans
      (hx.low.trans prev)), ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, List.length_cons, spent_cons,
        show xs.length + 1 + (x.amount + spent xs) =
          (1 + x.amount) + (xs.length + spent xs) by omega, Nat.add_mul]
      exact Nat.add_le_add hx.limit cost
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · rw [spent_cons, ← Nat.sub_sub]
      exact done

/-- A common bound on the sum of the rectangle charges for a whole run. -/
def total (c : Schedule) (K : ℕ) (Z : Program) (n m g w P U : ℕ) :=
  Meter.limit c n * (2 * Unit c K Z n m g w P U)

theorem aggregate (start : base.size ≤ U) (path : Chain base xs last)
    (ok : spent xs ≤ Meter.limit c n) :
    (∀ x ∈ xs, x.Within U) ∧
    (xs.map Visit.bill).sum ≤ spent xs * (2 * Unit c K Z n m g w P U) ∧
    (xs.map Visit.bill).sum ≤ total c K Z n m g w P U ∧
    (xs.map Visit.ticks).sum + xs.length ≤ (xs.map Visit.bill).sum ∧
    (xs.map Visit.elapsed).sum + xs.length ≤ (xs.map Visit.bill).sum ∧
    (xs.map Visit.peakGrowth).sum ≤ 2 * (xs.map Visit.elapsed).sum ∧
    base ≤ last ∧ last ≤ base + spent xs * capacity c n m g w ∧
    last.size ≤ cursorBits c n m g w U := by
  obtain ⟨all, charge, low, high, done⟩ := iterate (Cursor.initial start le_rfl) path ok
  have count := length_le xs
  have sharper : (xs.map Visit.bill).sum ≤ spent xs * (2 * Unit c K Z n m g w P U) := by
    rw [← Nat.mul_assoc]
    exact charge.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨ticks, time, peak⟩ := actual xs
  exact ⟨all, sharper, sharper.trans (Nat.mul_le_mul_right _ ok), ticks, time, peak,
    low, high.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _), done.bits⟩

#print axioms total
#print axioms Visit.amount
#print axioms Visit.bill
#print axioms Visit.ticks
#print axioms Visit.elapsed
#print axioms Visit.peakGrowth
#print axioms Visit.next
#print axioms spent
#print axioms spent_cons
#print axioms Visit.positive
#print axioms Visit.paid
#print axioms Visit.step
#print axioms length_le
#print axioms actual
#print axioms iterate
#print axioms aggregate

end CVPRelease.RectEnvelope
