import ExactCVP.ReleaseWalkState
import ExactCVP.ReleaseWalkAdvanceVote
import ExactCVP.ReleaseWalkAdvanceBoundary

/-!
# Fixed RAM transition after a signed walk vote

* `text` consists of 57 direct instructions. `fragment_eq` identifies
  the single list `code` at every absolute PC.
* `runs` and `dispatch_runs` implement the two descriptions of the next
  cursor. `advance` packages both readings, the exact write prefix, the
  cost bound and physical resumption in any caller.
* `placed`, `move` and `embedded` specialize execution to a live site.
  `Return.protected_at` applies even partway through the transition.
* `after_vote` links the fragment at the end of a real majority loop.
  Only a caller returning to another node needs to arrange a new call.
* `Boundary` tests both stopped phases, sibling and level changes,
  intermediate positive replies and a destructive continuation.

All arithmetic inputs come from the resident cursor, the side in 211 and
the answer in 229. No condition about the truth of that answer is used.
-/

namespace CVPRelease.WalkAdvance

open WalkState CVP.Checks.AVW.HighBits
open LinftySVP.Algorithm (Memory Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose Guest

variable {h P : ℕ} {s : State} {m : Memory} {b : Bool}

theorem budget_eq (h P : ℕ) :
    (budget h P).ticks = 57 ∧ (budget h P).time = 57 * (28 + (width h P + 12)^2) :=
  ⟨rfl, rfl⟩

/-- The implementation uses a strict subset of the permitted words.
It leaves 256 and the upper part of the scratch range untouched. -/
theorem writes_subset :
    writes ⊆ Finset.Icc 20 99 ∪ Finset.Icc 241 249 ∪ {255, 256} := by
  intro i
  simp only [mem_writes, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  omega

/-- One vote, one exact successor, and an unchanged caller beyond the
write set. The returned RAM state is live at the next PC. The residual
fuel belongs entirely to the caller. -/
theorem advance (hp : 2 ≤ P) (side : m 211 = P) (a : s.At h P m)
    (v : s.Valid h) (ask : s.phase = .ask) (bit : m 229 = Verdict.word b) :
    Runs (window h P) text m 57 writes (fun u =>
      (s.step b).At h P u ∧ (dispatch m).At h P u ∧ (State.read u).Valid h ∧
        u 34 = blocks P) ∧
    PrefixIn text m 57 writes ∧
    bill m ≤ 57 * (28 + (width h P + 12)^2) ∧
    ∀ (H : Program) (z : Machine), z.mem = m → z.halted = false → Placed H z.pc code →
      ∃ y, Return H h P z y (s.step b) ∧
        y.halted = false ∧ y.pc = z.pc + 57 ∧ y.time = z.time + bill m ∧
        SameOutside writes m y.mem ∧ (dispatch m).At h P y.mem ∧
        ∀ n, run H (57+n) z = run H n y := by
  have cert := checked hp side a v ask bit
  have eq := a.dispatch bit
  have cursor := cert.result.1
  have pre := prefixIn_block ops cert.safe cert.targets
  rw [length_ops] at pre
  refine ⟨?_, pre, (bill_le cert.safe).trans_eq (budget_eq h P).2, ?_⟩
  · change Runs (window h P) text m ticks writes _
    rw [← length_ops]
    apply Runs.block ops cert.safe cert.targets
    rw [eq, cursor.read]
    exact ⟨cursor, cursor, v.step b, cert.result.2⟩
  · intro H z hz live pl
    subst m
    obtain ⟨y, out⟩ := placed hp side a v ask bit live pl
    refine ⟨y, out, out.move.path.live, ?_, out.move.path.time, out.same, ?_, out.resume⟩
    · rw [out.next, text_size, ticks]
    · rw [eq]
      exact out.cursor

/-- Widen the common window for use in a caller's own certificate. -/
theorem safe_widen {w : Window} {os : Ops} (room : 258 ≤ w.hi) (wide : width h P ≤ w.width)
    (safe : safeBlock (window h P) os m) : safeBlock w os m := by
  have bound : ((window h P).env 0).width ≤ (w.env 0).width := by
    have hi : max (window h P).hi 0 ≤ max w.hi 0 := max_le_max room le_rfl
    exact Nat.add_le_add_right (Nat.add_le_add wide (Nat.size_le_size hi)) 2
  induction os generalizing m with
  | nil => trivial
  | cons op os ih =>
    exact ⟨safe.1, ⟨fun i hi => (safe.2.1.1 i hi).trans_le room,
      fun z hz => (safe.2.1.2 z hz).trans bound⟩, ih safe.2.2⟩

/-- A caller may share a wider window and enlarge the write allowance.
Only the direct register bank is addressed. -/
theorem runs_in {w : Window} {E : Finset ℕ} (room : 258 ≤ w.hi) (wide : width h P ≤ w.width)
    (allow : writes ⊆ E) (hp : 2 ≤ P) (side : m 211 = P) (a : s.At h P m)
    (v : s.Valid h) (ask : s.phase = .ask) (bit : m 229 = Verdict.word b) :
    Runs w text m ticks E ((dispatch m).At h P) := by
  have cert := checked hp side a v ask bit
  have path := Runs.block (post := (s.step b).At h P) ops
    (safe_widen room wide cert.safe) cert.targets cert.result.1
  rw [a.dispatch bit]
  exact path.mono allow length_ops.le (fun _ _ result => result)

#print axioms ops
#print axioms text
#print axioms code
#print axioms ticks
#print axioms window
#print axioms budget
#print axioms deterministic
#print axioms text_size
#print axioms fragment_eq
#print axioms mem_writes
#print axioms writes_subset
#print axioms operand_width
#print axioms budget_eq
#print axioms runs
#print axioms dispatch_runs
#print axioms runs_in
#print axioms advance
#print axioms placed
#print axioms move
#print axioms embedded
#print axioms after_vote
#print axioms Boundary.nonfinal_positive
#print axioms Boundary.second_group
#print axioms Boundary.closing_child
#print axioms Boundary.all_negative
#print axioms Boundary.early_best
#print axioms Boundary.last_positive
#print axioms Boundary.finish_zero
#print axioms Boundary.finish_last
#print axioms Boundary.destructive_suffix

end CVPRelease.WalkAdvance
