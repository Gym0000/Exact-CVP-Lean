import ExactCVP.ReleaseDebitAccount

/-! # Balance at every visited group and cost across calls -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {P : Program} {c : Schedule} {n v Q : ℕ} {s z : State} {link : Link}
    {xs paid rest : Rows} {es : List Event} {e : Event}
variable {prior later : List Event}

theorem Event.Valid.conserve (h : e.Valid P c n v) :
    e.stop.mem 135 + e.debit = (e.credit : ℤ) := by
  by_cases ok : charge c n v e.row ≤ e.credit
  · obtain ⟨yes, _, same⟩ := h.call.result.paid ok
    rw [Event.debit, ite_eq_left yes, same]
  · obtain ⟨no, credit, _⟩ := h.call.result.rejected (lt_of_not_ge ok)
    simp [Event.debit, no, credit]

/-- Cutting strictly before a visited event yields a complete successful
execution on the preceding rows, with the original physical calls. -/
theorem Trace.before_event (h : Trace P c n v link s Q xs es paid rest z)
    (cut : es = prior ++ e :: later) :
    ∃ a, Trace P c n v link s Q (prior.map Event.row) prior (prior.map Event.row) [] a ∧
      link e.row a e.start ∧ a.mem 135 = (e.credit : ℤ) ∧ e.Valid P c n v := by
  induction h generalizing prior with
  | done => simp at cut
  | @abort a event rows initial supply valid off =>
    cases prior with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj cut
      exact ⟨a, .done initial, supply, initial, valid⟩
    | cons => simp at cut
  | @paid a b event rows prefixRows suffixRows events initial supply valid yes tail ih =>
    cases prior with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj cut
      exact ⟨a, .done initial, supply, initial, valid⟩
    | cons first prior =>
      obtain ⟨rfl, eq⟩ := List.cons.inj cut
      obtain ⟨u, history, rest⟩ := ih eq
      exact ⟨u, .paid initial supply valid yes history, rest⟩

/-- At each entry, the measured credit and sum are exact. At the return,
the flag is equivalent to affordability of the entire prefix through this
group. Even a failed attempt satisfies the final conservation equation. -/
theorem Trace.prefix_balance (h : Trace P c n v link s Q xs es paid rest z)
    (cut : es = prior ++ e :: later) :
    (prior.map Event.debit).sum = (bill c n v (prior.map Event.row) : ℤ) ∧
    bill c n v (prior.map Event.row) + e.credit = Q ∧
    e.start.mem 135 + (prior.map Event.debit).sum = (Q : ℤ) ∧
    (e.stop.mem 136 = 1 ↔ bill c n v (prior.map Event.row) + charge c n v e.row ≤ Q) ∧
    e.stop.mem 135 + ((prior ++ [e]).map Event.debit).sum = (Q : ℤ) := by
  obtain ⟨a, before, _, credit, valid⟩ := h.before_event cut
  have bal := before.residual
  have keep := valid.conserve
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    valid.call.input.credit, valid.call.result.exact.1, before.spent]
  omega

/-- Total words in 31 and 137 include the failed attempt if one occurred.
This is the count of *attempted* blocks, whereas only successful prices
are subtracted from the credit. -/
theorem Trace.attempted (h : Trace P c n v link s Q xs es paid rest z) :
    (es.map fun a => a.stop.mem 31).sum =
      (TileCount.scheduleCount n v (paid ++ rest.take 1) : ℤ) ∧
    (es.map fun a => a.stop.mem 137).sum = (bill c n v (paid ++ rest.take 1) : ℤ) := by
  rw [← h.split.2, ← TileCount.total_schedules, TileCount.total, bill, List.map_map,
    List.map_map, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
  constructor <;> apply congrArg List.sum <;> apply List.map_congr_left
  · exact fun a ha => (h.valid a ha).call.result.count
  · exact fun a ha => (h.valid a ha).call.result.cost

theorem Trace.credit_le (h : Trace P c n v link s Q xs es paid rest z) (he : e ∈ es) :
    e.credit ≤ Q := by
  obtain ⟨before, after, cut⟩ := List.append_of_mem he
  have bal := (h.prefix_balance cut).2.1
  omega

theorem Trace.length_le (h : Trace P c n v link s Q xs es paid rest z) :
    es.length ≤ xs.length := by
  have eq := congrArg List.length h.split.2
  rw [List.length_map, List.length_append, List.length_take] at eq
  rw [h.split.1, List.length_append]
  omega

private theorem sum_bound {f : Event → ℕ} {bound : ℕ} (h : ∀ a ∈ es, f a ≤ bound) :
    (es.map f).sum ≤ es.length * bound := by
  induction es with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) (h a List.mem_cons_self)

/-- Only debit calls are charged here. The cost of the caller's interleaved
work is separate. B bounds the original credit and the *visited* inputs.
No bound on the size or values of an unvisited suffix is necessary. -/
theorem Trace.cost {B p : ℕ} (h : Trace P c n v link s Q xs es paid rest z)
    (data : ∀ a ∈ es, width c v a.row Q ≤ B)
    (pc : ∀ a ∈ es, addressBits a.start.pc ≤ p) :
    (es.map Event.ticks).sum ≤ es.length * (2*n+33) ∧
    (es.map Event.elapsed).sum ≤ es.length * timeBound n B p := by
  refine ⟨sum_bound fun a ha => (h.valid a ha).call.ticks, sum_bound ?_⟩
  intro a ha
  have credit := Nat.size_le_size (h.credit_le ha)
  have old := data a ha
  have le : width c v a.row a.credit ≤ B := by unfold width at old ⊢; omega
  have time := (h.valid a ha).time
  apply le_trans _ (timeBound_mono le (pc a ha))
  unfold Event.elapsed
  omega

#print axioms Trace.prefix_balance
#print axioms Trace.attempted
#print axioms Trace.cost

end CVPRelease.Debit
