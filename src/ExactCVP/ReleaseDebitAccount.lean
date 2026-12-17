import ExactCVP.ReleaseDebitTrace

/-! # Exact credit conservation and the first unpaid group -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

def bill (c : Schedule) (n v : ℕ) (xs : Rows) := (xs.map (charge c n v)).sum

/-- Only successfully debited words enter the physical running sum. -/
def Event.debit (e : Event) : ℤ := if e.stop.mem 136 = 1 then e.stop.mem 137 else 0

variable {P : Program} {c : Schedule} {n v Q : ℕ} {s z : State} {link : Link}
    {xs paid rest : Rows} {es : List Event} {e : Event}
variable {row : ℕ × ℕ} {ys : Rows}

theorem bill_cons (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (xs : Rows) :
    bill c n v (row :: xs) = charge c n v row + bill c n v xs := by
  simp [bill]

theorem bill_append (c : Schedule) (n v : ℕ) (xs ys : Rows) :
    bill c n v (xs ++ ys) = bill c n v xs + bill c n v ys := by
  simp [bill]

theorem bill_total (c : Schedule) (n v : ℕ) (xs : Rows) :
    bill c n v xs = Meter.tile c n * TileCount.total n v xs := by
  induction xs with
  | nil => simp [bill, TileCount.total]
  | cons row xs ih => rw [bill_cons, TileCount.total_cons, Nat.mul_add, ih, charge]

theorem bill_schedules (c : Schedule) (n v : ℕ) (xs : Rows) :
    bill c n v xs = Meter.tile c n * TileCount.scheduleCount n v xs := by
  rw [bill_total, TileCount.total_schedules]

theorem Trace.split (h : Trace P c n v link s Q xs es paid rest z) :
    xs = paid ++ rest ∧ es.map Event.row = paid ++ rest.take 1 := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | abort => exact ⟨rfl, rfl⟩
  | paid _ _ _ _ _ ih => simp only [List.map_cons, List.cons_append, ih.1, ih.2, and_self]

theorem Trace.residual (h : Trace P c n v link s Q xs es paid rest z) :
    0 ≤ z.mem 135 ∧ (bill c n v paid : ℤ) + z.mem 135 = (Q : ℤ) := by
  induction h with
  | done initial => simp [bill, initial]
  | abort _ _ valid off =>
    have fail := valid.call.result.exact.2.mp off
    simp [bill, (valid.call.result.rejected fail).2.1]
  | paid _ _ valid yes _ ih =>
    have ok := valid.call.result.exact.1.mp yes
    rw [bill_cons]
    omega

theorem Trace.spent (h : Trace P c n v link s Q xs es paid rest z) :
    (es.map Event.debit).sum = (bill c n v paid : ℤ) := by
  induction h with
  | done => rfl
  | abort _ _ _ off => simp [Event.debit, off, bill]
  | paid _ _ valid yes _ ih =>
    rw [List.map_cons, List.sum_cons, ih, bill_cons, Nat.cast_add]
    simp only [Event.debit, ite_eq_left yes, valid.call.result.cost]

/-- At the boundary, every earlier payment succeeded, the failed event is
last and its exact price exceeds the residual. Its suffix is never visited. -/
theorem Trace.first_overrun (h : Trace P c n v link s Q xs es paid rest z)
    (tail : rest = row :: ys) :
    ∃ prior e, es = prior ++ [e] ∧ prior.map Event.row = paid ∧
      (∀ a ∈ prior, a.stop.mem 136 = 1) ∧ e.row = row ∧ z = e.stop ∧
      z.mem 136 = 0 ∧ z.mem 135 = e.start.mem 135 ∧ z.mem 135 < z.mem 137 ∧
      bill c n v paid ≤ Q ∧ Q < bill c n v paid + charge c n v row := by
  induction h with
  | done => cases tail
  | @abort a event rows _ _ valid off =>
    cases tail
    have fail := valid.call.result.exact.2.mp off
    obtain ⟨_, credit, less⟩ := valid.call.result.rejected fail
    exact ⟨[], event, rfl, rfl, by simp, rfl, rfl, off,
      credit.trans valid.call.input.credit.symm, less, Nat.zero_le _,
      by simpa [bill] using fail⟩
  | @paid a b event rows prefixRows suffixRows events _ _ valid yes _ ih =>
    obtain ⟨prior, last, eq, counts, flags, name, final, zero, same, lt, le, overrun⟩ := ih tail
    have ok := valid.call.result.exact.1.mp yes
    refine ⟨event :: prior, last, by rw [eq, List.cons_append], by rw [List.map_cons, counts],
      List.forall_mem_cons.mpr ⟨yes, flags⟩, name, final, zero, same, lt, ?_, ?_⟩ <;>
      rw [bill_cons] <;> omega

/-- After the first failed group, changing even the length of the unvisited
suffix preserves the entire trace, including all of its physical states. -/
theorem Trace.abort_suffix (h : Trace P c n v link s Q xs es paid rest z)
    (tail : rest = row :: ys) (other : Rows) :
    Trace P c n v link s Q (paid ++ row :: other) es paid (row :: other) z := by
  induction h with
  | done => cases tail
  | abort initial supply valid off =>
    cases tail
    exact .abort initial supply valid off
  | paid initial supply valid yes _ ih =>
    exact .paid initial supply valid yes (ih tail)

theorem Trace.success_iff (h : Trace P c n v link s Q xs es paid rest z) :
    rest = [] ↔ bill c n v xs ≤ Q := by
  constructor
  · intro done
    rw [h.split.1, done, List.append_nil]
    have := h.residual
    omega
  · intro ok
    cases t : rest with
    | nil => rfl
    | cons row ys =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fail⟩ := h.first_overrun t
      rw [h.split.1, t, bill_append, bill_cons] at ok
      omega

/-- With the empty traversal initialized to success the last physical bit
decides the full budget. On nonempty input the old flag is arbitrary. -/
theorem Trace.final_flag (h : Trace P c n v link s Q xs es paid rest z)
    (empty : xs = [] → s.mem 136 = 1) :
    z.mem 136 = if rest = [] then 1 else 0 := by
  induction h with
  | done => simpa using empty rfl
  | abort _ _ _ off => simpa
  | paid _ _ _ yes _ ih => exact ih fun _ => yes

/-- The measured physical payments sum to the scheduled charge of the paid
prefix. The actual residual is the entry credit minus those payments. -/
theorem Trace.account (h : Trace P c n v link s Q xs es paid rest z) :
    s.mem 135 - z.mem 135 = (es.map Event.debit).sum ∧
    (es.map Event.debit).sum = ((Meter.tile c n * TileCount.scheduleCount n v paid : ℕ) : ℤ) ∧
    z.mem 135 = ((Q - bill c n v paid : ℕ) : ℤ) ∧
    (rest = [] ↔ Meter.tile c n * TileCount.scheduleCount n v xs ≤ Q) := by
  have bal := h.residual
  rw [h.initial, h.spent, ← bill_schedules, ← bill_schedules, h.success_iff]
  omega

theorem Trace.records {Z : Program} {τ : ℕ → ℕ} {lengths : List ℕ}
    (h : Trace P c n v link s Q xs es paid rest z)
    (supported : List.Forall₂ (TileCount.RecordLength n v Z τ) paid lengths) :
    s.mem 135 - z.mem 135 = ((Meter.tile c n * lengths.sum : ℕ) : ℤ) := by
  rw [h.account.1, h.account.2.1, TileCount.schedules_records supported]

#print axioms bill_schedules
#print axioms Trace.first_overrun
#print axioms Trace.abort_suffix
#print axioms Trace.account
#print axioms Trace.records

end CVPRelease.Debit
