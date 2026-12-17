import ExactCVP.ReleaseRectEnvelopeOnline

/-!
# Prefixes that end in either acceptance or rejection

The code and the functional online loop have two ways to expose the
paid prefix. Both yield the required budget hypothesis for iteration.
Only the paid dimensions are matched, in order and with repetitions.
-/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Program State)
open Spec (Basis Coeff)
open Twice (Pair)

variable {H Z : Program} {T : ℕ → ℕ} {c : Schedule} {K n m g w P U base Q last v : ℕ}
  {xs : List (Visit H Z T c K n m g w P)}

def Visit.row (x : Visit H Z T c K n m g w P) := (x.a, x.b)

theorem spent_eq (depth : ∀ x ∈ xs, x.v = v) :
    spent xs = Debit.bill c n v (xs.map Visit.row) := by
  rw [spent, Debit.bill, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [Visit.amount, depth x hx]
  rfl

/-- The observed change of register 135, the successful debits and
the sum used for the rectangle bound all coincide. A rejected attempt
may have nonzero price in 137 but pays for no additional rectangle. -/
theorem trace_account {link : Debit.Link} {s z : State} {rows paid rest : TileCount.Rows}
    {events : List Debit.Event} (trace : Debit.Trace H c n v link s Q rows events paid rest z)
    (dims : xs.map Visit.row = paid) (depth : ∀ x ∈ xs, x.v = v) :
    s.mem 135 - z.mem 135 = (spent xs : ℤ) ∧
    (events.map Debit.Event.debit).sum = (spent xs : ℤ) ∧
    spent xs ≤ Q ∧ z.mem 135 = ((Q - spent xs : ℕ) : ℤ) := by
  rw [spent_eq depth, dims]
  have residual := trace.residual
  exact ⟨trace.account.1.trans trace.spent, trace.spent, by omega, trace.account.2.2.1⟩

theorem trace_bound {link : Debit.Link} {s z : State} {rows paid rest : TileCount.Rows}
    {events : List Debit.Event} (trace : Debit.Trace H c n v link s Q rows events paid rest z)
    (dims : xs.map Visit.row = paid) (depth : ∀ x ∈ xs, x.v = v)
    (start : base.size ≤ U) (path : Chain base xs last) (credit : Q ≤ Meter.limit c n) :
    (∀ x ∈ xs, x.Within U) ∧
    (xs.map Visit.bill).sum ≤ (s.mem 135 - z.mem 135).toNat * (2 * Unit c K Z n m g w P U) ∧
    (xs.map Visit.bill).sum ≤ Q * (2 * Unit c K Z n m g w P U) ∧
    Cursor c n m g w U base (z.mem 135).toNat last := by
  obtain ⟨change, _, ok, endAt⟩ := trace_account trace dims depth
  obtain ⟨all, charge, _⟩ := aggregate start path (ok.trans credit)
  have done := (iterate (Cursor.initial start credit) path ok).2.2.2.2
  rw [change, Int.toNat_natCast, endAt, Int.toNat_natCast]
  exact ⟨all, charge, charge.trans (Nat.mul_le_mul_right _ ok), done⟩

/-- The first gate may have consumed some or all of the balance. This
statement includes its immediate failure branch and the empty traversal. -/
theorem online_bound {link : Debit.Link} {s z : State} {rows paid rest : TileCount.Rows}
    {events : List Debit.Event} {u r : ℕ}
    (run : Debit.Online H ⟨c,n,u,v,r⟩ link s rows events paid rest z)
    (dims : xs.map Visit.row = paid) (depth : ∀ x ∈ xs, x.v = v)
    (start : base.size ≤ U) (path : Chain base xs last) :
    (∀ x ∈ xs, x.Within U) ∧
    (xs.map Visit.bill).sum ≤
      (Meter.limit c n - (u+v+r)) * (2 * Unit c K Z n m g w P U) ∧
    last.size ≤ cursorBits c n m g w U := by
  have ok : spent xs ≤ Meter.limit c n - (u+v+r) := by
    cases pass : (BudgetGate.Request.mk c n u v r).pass with
    | false =>
      have empty := (run.declined pass).2.1
      rw [spent_eq depth, dims, empty]
      exact Nat.zero_le _
    | true => exact (trace_account (run.active pass) dims depth).2.2.1
  have credit := ok.trans (Nat.sub_le ..)
  obtain ⟨all, cost, _⟩ := aggregate start path credit
  have tail := (iterate (Cursor.initial start le_rfl) path credit).2.2.2.2
  exact ⟨all, cost.trans (Nat.mul_le_mul_right _ ok), tail.bits⟩

/-- A functional paid prefix can be used before any full-run success
event is known. In particular `keys` may be the suffix at a recursive
call of `OnlineLimit.loop`. -/
theorem paid_prefix (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (raw : List (Pair n)) (keys : List (Coeff n)) (v Q : ℕ) (depth : ∀ x ∈ xs, x.v = v)
    (dims : xs.map Visit.row =
      (OnlineLimit.paid (OnlineLimit.debit A t t₁ t₂ c h v raw) keys Q).map
        (GroupCredit.dimensions A t t₁ t₂ h raw)) :
    spent xs ≤ Q := by
  rw [spent_eq depth, dims, Debit.bill, List.map_map]
  exact OnlineLimit.bounded (OnlineLimit.debit A t t₁ t₂ c h v raw) keys Q

#print axioms Visit.row
#print axioms spent_eq
#print axioms trace_account
#print axioms trace_bound
#print axioms online_bound
#print axioms paid_prefix

end CVPRelease.RectEnvelope
