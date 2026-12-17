import ExactCVP.ReleaseForestCostBuild

/-!
# Boundaries of the accounting

The tests distinguish a terminal singleton from exhaustion, an empty
captured table from a singleton, and a one-sided failure from a missing
call. Large tapes are checked by their exact lengths and the all-false
reader theorem, without constructing an exponentially long literal.
-/

namespace CVPRelease.ForestCost

open CVP CVP.IntegerAveraging RationalChart

variable {p n b f : ℕ} {C : Call p} {u : ℚ}

theorem zero_fuel (C : Call p) (n b : ℕ) (tape : List Bool) (prior : List ℕ) :
    C.run n b 0 tape prior = ([], tape, prior) ∧ History n b 0 C [] [] :=
  ⟨rfl, .exhausted _⟩

theorem full_cut (h : C.cut n = C.rank) (b f : ℕ) (tape : List Bool) (prior : List ℕ) :
    C.run n b (f+1) tape prior = ([fun _ => 0], tape, prior) ∧
    (C.eval RecPlan.fair n b (f+1)).support = {[fun _ => 0]} ∧
    tapeBudget n b (Call.peak n (f+1) C) (C.out n) = 0 := by
  have hz : C.out n = 0 := Nat.sub_eq_zero_of_le h.ge
  have stop := (C.stopped n).mpr hz
  refine ⟨Call.run_stop stop .., ?_, ?_⟩
  · rw [Call.eval_stop _ stop]
    exact PMF.support_pure _
  · rw [hz, tapeBudget, recordBudget, Nat.sub_self, Nat.zero_mul]

theorem rank_zero (A : Spec.Basis p 0) (t : Fin p → ℚ) (v : ℚ) (b : ℕ)
    (tape : List Bool) (prior : List ℕ) :
    RecPlan.build capture 0 b A t v (tape, prior) = ([fun _ => 0], tape, prior) ∧
      (RecPlan.build RecPlan.fair 0 b A t v).support = {[fun _ => 0]} := by
  let D : Call p := ⟨0, A, t, v⟩
  obtain ⟨h₁, h₂, _⟩ := full_cut (C := D) (n := 0) (Projector.step_empty A v 0).1 b 0 tape prior
  exact ⟨h₁, h₂⟩

theorem empty_request (C : Call p) (n b : ℕ) :
    (C.reader n []).bits = 0 ∧ C.request n b [] = rows n b C.rank * route (C.inner n + 1) := by
  have he : (C.reader n []).bits = 0 := (C.reader_eq n []).trans rfl
  exact ⟨he, by rw [C.request_eq, he, Nat.zero_add]⟩

/-- With a nonempty capture the ticket alone makes the block strictly longer. -/
theorem request_strict (C : Call p) (n b : ℕ) (hp : 0 < C.variance)
    (xs : C.Output n) (pos : 0 < xs.length) : C.request n b [] < C.request n b xs := by
  have hq : 0 < C.scale n := variance_pos hp _ _
  have ht : precision n xs.length ≤ C.ticketWidth n xs :=
    (weights_spec C.basis (C.cut n) C.target hq n xs pos).2.2.2.1
  have hpos : 0 < C.ticketWidth n xs := (Nat.succ_pos _).trans_le ht
  rw [(empty_request ..).2, C.request_eq, C.reader_eq, mark, ite_eq_left pos]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left
    (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) hpos) _)) (rows_pos ..)

/-- A proper cut has an actual failing history, for every child table
and regardless of the supplied confidence. -/
theorem false_emit (C : Call p) (n b : ℕ) (q : ℚ) (xs : C.Output n) :
    C.raw n b xs (fun _ => false) = [] ∧ C.result n b q xs (fun _ => false) = [] :=
  ⟨TableRows.execute_false .., TableRows.rows_false ..⟩

theorem empty_support_iff (C : Call p) (n b f : ℕ) :
    [] ∈ (C.eval RecPlan.fair n b (f+1)).support ↔ 0 < C.out n := by
  cases move : (C.step n).variance with
  | none =>
    rw [Call.eval_stop _ move]
    have hz := (C.stopped n).mp move
    change [] ∈ (PMF.pure ([fun _ => 0] : C.Output n)).support ↔ _
    rw [PMF.mem_support_pure_iff]
    exact ⟨fun h => (by cases h), fun h => False.elim ((Nat.ne_of_gt h) hz)⟩
  | some u =>
    have pos := Nat.pos_of_ne_zero fun h => Option.some_ne_none u
      (move.symm.trans ((C.stopped n).mpr h))
    obtain ⟨_, prev, _⟩ := run_history (C.child n u) n b f [] []
    have h := History.emit move prev (fun _ => false)
    rw [(false_emit ..).2] at h
    exact ⟨fun _ => pos, fun _ => h.support⟩

/-- A failure at a child emit can propagate all the way to the next
block. The real next request then pays for routing only. -/
theorem two_empty {v : ℚ} (outer : (C.step n).variance = some u)
    (inner : ((C.child n u).step n).variance = some v) (b f : ℕ) :
    ∃ s ss, History n b (f+2) C [] (s :: ss) ∧
      s.captured = 0 ∧ s.raw = 0 ∧ s.kept = 0 ∧ s.payload = 0 ∧
      s.fresh = rows n b (C.out n) * route (s.inner+1) := by
  let D := C.child n u
  have ho : 0 < D.out n := Nat.pos_of_ne_zero fun h =>
    Option.some_ne_none v (inner.symm.trans ((D.stopped n).mpr h))
  obtain ⟨ss, prev⟩ := history_of_support ((empty_support_iff D n b f).mpr ho)
  have h := History.emit outer prev (fun _ => false)
  obtain ⟨hr, he⟩ := false_emit D n b (C.scale n) []
  change History n b (f+2) C (D.result n b (C.scale n) [] (fun _ => false)) _ at h
  rw [he] at h
  refine ⟨_, _, h, rfl, ?_, congrArg List.length he, (empty_request D n b).1,
    (empty_request D n b).2⟩
  exact (D.slot_raw ..).trans (congrArg List.length hr)

/-- No slack in the ticket width on the terminal singleton. -/
theorem ticket_single {m k : ℕ} (A : Spec.Basis p m) (t : Fin p → ℚ)
    {Q : ℚ} (hq : 0 < Q) (n : ℕ) (xs : List (Vec (m-k))) (len : xs.length = 1) :
    ticket A k t Q n xs = precision n 1 := by
  have pos : 0 < xs.length := len ▸ Nat.zero_lt_one
  have ht := IntegerTable.total_bounds (scores A k t xs) pos Q (precision n xs.length) hq
  have eq : Suffix.total (weights A k t Q n xs pos) = 2 ^ precision n xs.length :=
    le_antisymm (ht.2.trans_eq (by rw [len, Nat.one_mul])) ht.1
  rw [ticket, dite_eq_left pos, eq, Nat.clog_pow _ _ (by decide), len]

theorem single_failure (go : (C.step n).variance = some u)
    (stop : ((C.child n u).step n).variance = none) (hu : 0 < u) (b : ℕ) :
    let D := C.child n u
    ∃ s, History n b 2 C [] [s] ∧ s.captured = 1 ∧ s.raw = 0 ∧ s.kept = 0 ∧
      s.records = rows n b D.rank ∧ s.fresh =
        rows n b D.rank * (mark n (D.cut n) 1 (precision n 1) (D.width n) + route (D.inner n+1)) := by
  intro D
  let xs : D.Output n := [fun _ => 0]
  have prev : History n b 1 D xs [] := .stop stop
  let x : Front.Bits (D.request n b xs) := fun _ => false
  have h := History.emit go prev x
  obtain ⟨hr, he⟩ := false_emit D n b (C.scale n) xs
  change History n b 2 C (D.result n b (C.scale n) xs (fun _ => false)) _ at h
  rw [he] at h
  have hq : 0 < D.scale n := variance_pos hu _ _
  have ht : D.ticketWidth n xs = precision n 1 :=
    ticket_single (k := D.cut n) D.basis D.target hq n xs rfl
  refine ⟨_, h, rfl, (D.slot_raw ..).trans (congrArg List.length hr),
    congrArg List.length he, ?_, ?_⟩
  · exact (shape (D.inner n) (Regime.pad n) (D.reps n b) (D.reader n xs).sample x).records
  · change D.request n b xs = _
    rw [D.request_eq, D.reader_eq, ht]
    rfl

namespace Boundary

/-- A true zero initial cut. The successor must now take the entire rank. -/
def start : Call 1 :=
  ⟨1, fun _ _ => Exact.integer 1024, fun _ => Exact.zero, Exact.integer 1⟩

def next : Call 1 := start.child 1 (Exact.integer 268435456)

theorem zero_then_full :
    start.cut 1 = 0 ∧ (start.step 1).variance = some (Exact.integer 268435456) ∧
      next.rank = 1 ∧ next.cut 1 = 1 ∧ (next.step 1).variance = none ∧
      next.inner 1 + 1 = 24 ∧ next.width 1 = 33 := by
  decide +kernel

theorem numbers :
    treeCap 1 1 = 32 ∧ next.reps 1 0 = 96 ∧ rows 1 0 1 = 3072 ∧
    route 24 = 1176 ∧ indexCap 1 0 1 = 12 ∧
    recordBudget 1 0 1 = 4096 ∧ tapeBudget 1 0 33 0 = 0 := by
  decide +kernel

/-- One supported public run. There is a single call for bits. Its
nonempty suffix costs three five-bit tickets and one scalar chunk per
record. Even though all trees fail, the full block was requested. -/
theorem failed_build :
    ∃ s, History 1 0 2 start [] [s] ∧ s.captured = 1 ∧ s.raw = 0 ∧ s.kept = 0 ∧
      s.records = 3072 ∧ s.fresh = 3072 * (15 + ScalarBounds.tapeBound 33 1 + 1176) := by
  obtain ⟨_, go, rank, hk, stop, depth, hw⟩ := zero_then_full
  obtain ⟨s, h, hc, hr, he, count, fresh⟩ :=
    single_failure go stop (by decide +kernel) 0
  change s.records = rows 1 0 next.rank at count
  change s.fresh = rows 1 0 next.rank *
    (mark 1 (next.cut 1) 1 (precision 1 1) (next.width 1) + route (next.inner 1+1)) at fresh
  rw [rank, numbers.2.2.1] at count fresh
  rw [hk, hw, depth] at fresh
  exact ⟨s, h, hc, hr, he, count, fresh.trans (by decide +kernel)⟩

/-- Direct test of tape order, a zero request, leftover bits and a prior log. -/
theorem dispatch :
    let a := capture 2 ([true, false, true, true], [3])
    let b := capture 0 a.2
    let c := capture 1 b.2
    List.ofFn a.1 = [true, false] ∧ List.ofFn b.1 = [] ∧ List.ofFn c.1 = [true] ∧
      c.2 = ([true], [1, 0, 2, 3]) := by
  decide +kernel

end Boundary

#print axioms zero_fuel
#print axioms full_cut
#print axioms rank_zero
#print axioms empty_request
#print axioms request_strict
#print axioms false_emit
#print axioms empty_support_iff
#print axioms two_empty
#print axioms Boundary.start
#print axioms Boundary.next
#print axioms Boundary.zero_then_full
#print axioms Boundary.numbers
#print axioms ticket_single
#print axioms single_failure
#print axioms Boundary.failed_build
#print axioms Boundary.dispatch

end CVPRelease.ForestCost
