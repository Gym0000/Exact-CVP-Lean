import ExactCVP.ReleaseDebitPlaced

/-!
# Interleaving debits with the caller

An event records actual RAM states and clocks. The list of events and the
lists of rows are proof data only. The relation between a return and the
next entry is a parameter so the caller can include its own traversal and
deduplication executions. No code here reads ahead to the following group.
-/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

abbrev Link := (ℕ × ℕ) → State → State → Prop

structure Event where
  row : ℕ × ℕ
  credit : ℕ
  start : State
  stop : State
  ticks : ℕ

def Event.elapsed (e : Event) := e.stop.time - e.start.time

/-- All assertions about a visited group refer to its actual entry and return. -/
structure Event.Valid (P : Program) (c : Schedule) (n v : ℕ) (e : Event) : Prop where
  live : e.start.halted = false
  placed : At P e.start.pc (fragment ctl (lowered program) e.start.pc)
  call : Call c n v e.row e.credit e.start.mem e.stop.mem e.ticks
  pc : e.stop.pc = e.start.pc + 42
  running : e.stop.halted = false
  pure : run P e.ticks e.start = PMF.pure e.stop
  span : Span (window c n v e.row e.credit) e.stop.pc P e.start e.stop e.ticks
  prefixWrites : WritePrefix P e.start e.ticks footprint
  preserved : Preserved P e.start e.ticks
  accesses : AccessBelow P e.start e.ticks 257
  time : e.stop.time ≤ e.start.time +
    timeBound n (width c v e.row e.credit) (addressBits e.start.pc)

/-- The indices after the start state and credit are the entire schedule,
actual events, paid prefix, unpaid suffix and final state. A failed event
terminates the trace with its own group still unpaid. -/
inductive Trace (P : Program) (c : Schedule) (n v : ℕ) (link : Link) :
    State → ℕ → Rows → List Event → Rows → Rows → State → Prop
  | done {s : State} {Q : ℕ} (initial : s.mem 135 = (Q : ℤ)) :
      Trace P c n v link s Q [] [] [] [] s
  | abort {s : State} {e : Event} {xs : Rows} (initial : s.mem 135 = (e.credit : ℤ))
      (supply : link e.row s e.start) (valid : e.Valid P c n v) (off : e.stop.mem 136 = 0) :
      Trace P c n v link s e.credit (e.row :: xs) [e] [] (e.row :: xs) e.stop
  | paid {s z : State} {e : Event} {xs paid rest : Rows} {es : List Event}
      (initial : s.mem 135 = (e.credit : ℤ)) (supply : link e.row s e.start)
      (valid : e.Valid P c n v) (onFlag : e.stop.mem 136 = 1)
      (tail : Trace P c n v link e.stop (e.credit - charge c n v e.row) xs es paid rest z) :
      Trace P c n v link s e.credit (e.row :: xs) (e :: es) (e.row :: paid) rest z

/-- A caller obligation at the current group. The recursive obligation arises
only for the actual successful return. There is no condition on later inputs
after a failed test, nor any requirement that two groups coexist in memory. -/
def Supplies (P : Program) (c : Schedule) (n v : ℕ) (link : Link) :
    State → ℕ → Rows → Prop
  | _, _, [] => True
  | s, Q, row :: xs => ∃ a : State, link row s a ∧
      Input c n v row Q a.mem ∧ a.halted = false ∧
      At P a.pc (fragment ctl (lowered program) a.pc) ∧
      ∀ (u : State) (k : ℕ), Event.Valid P c n v ⟨row,Q,a,u,k⟩ → u.mem 136 = 1 →
        Supplies P c n v link u (Q - charge c n v row) xs

variable {P : Program} {c : Schedule} {n v Q : ℕ} {s z : State} {link : Link}
    {xs paid rest : Rows} {es : List Event} {e : Event}

theorem execute (initial : s.mem 135 = (Q : ℤ)) (host : Supplies P c n v link s Q xs) :
    ∃ es paid rest z, Trace P c n v link s Q xs es paid rest z := by
  induction xs generalizing s Q with
  | nil => exact ⟨[], [], [], s, .done initial⟩
  | cons row xs ih =>
    rw [Supplies] at host
    obtain ⟨a, supply, input, live, placed, next⟩ := host
    obtain ⟨k, u, call, pc, running, pure, span, wp, keep, seen, time⟩ :=
      program_placed input live placed
    let event : Event := ⟨row, Q, a, u, k⟩
    have valid : event.Valid P c n v :=
      ⟨live, placed, call, pc, running, pure, span, wp, keep, seen, time⟩
    by_cases ok : charge c n v row ≤ Q
    · obtain ⟨yes, left, _⟩ := call.result.paid ok
      obtain ⟨es, paid, rest, z, tail⟩ := ih left (next u k valid yes)
      exact ⟨event :: es, row :: paid, rest, z, .paid initial supply valid yes tail⟩
    · have off := (call.result.rejected (lt_of_not_ge ok)).1
      exact ⟨[event], [], row :: xs, u, .abort initial supply valid off⟩

theorem Trace.initial (h : Trace P c n v link s Q xs es paid rest z) : s.mem 135 = (Q : ℤ) := by
  cases h <;> assumption

theorem Trace.valid (h : Trace P c n v link s Q xs es paid rest z) :
    ∀ e ∈ es, e.Valid P c n v := by
  induction h with
  | done => simp
  | abort _ _ valid _ => simpa
  | paid _ _ valid _ _ ih => exact List.forall_mem_cons.mpr ⟨valid, ih⟩

/-- If the supplied links are physical deterministic caller executions, the
interleaving is itself a single physical execution of that host program. -/
theorem Trace.compose (h : Trace P c n v link s Q xs es paid rest z)
    (host : ∀ row a b, link row a b → ∃ k, run P k a = PMF.pure b) :
    ∃ k, run P (k + (es.map Event.ticks).sum) s = PMF.pure z := by
  induction h with
  | done => exact ⟨0, rfl⟩
  | abort _ supply valid _ =>
    obtain ⟨k, step⟩ := host _ _ _ supply
    exact ⟨k, by rw [run_add, step, PMF.pure_bind, List.map_singleton, List.sum_singleton, valid.pure]⟩
  | @paid a b event rows _ _ events _ supply valid _ _ ih =>
    obtain ⟨j, step⟩ := host _ _ _ supply
    obtain ⟨k, suffix⟩ := ih
    refine ⟨j+k, ?_⟩
    rw [List.map_cons, List.sum_cons, show j+k+(event.ticks+(events.map Event.ticks).sum) =
      j+(event.ticks+(k+(events.map Event.ticks).sum)) by omega,
      run_add, step, PMF.pure_bind, run_add, valid.pure, PMF.pure_bind, suffix]

#print axioms execute
#print axioms Trace.compose

end CVPRelease.Debit
