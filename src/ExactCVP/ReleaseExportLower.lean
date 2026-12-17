import ExactCVP.ReleaseExportFixtures

/-!
# A boundary of the raw-length contract

A journal may be arbitrarily longer than both the reply and the live
sparse guest. The result below applies to any fixed RAM program returning
a pure live state at its end. Only the required output header is used.
-/

namespace CVPRelease.Export
open LinftySVP.Algorithm Guest Fixtures

variable {P : Program} {s t u : State} {k j : ℕ}

theorem past_return (endPC : s.pc = P.length) (live : s.halted = false)
    (k : ℕ) : run P (1+k) s = PMF.pure {s with halted := true} := by
  have fetch : P[s.pc]? = none := List.getElem?_eq_none endPC.ge
  have step : run P 1 s = PMF.pure {s with halted := true} := by
    rw [run_one]
    simp [LinftySVP.Algorithm.step, FasterSVP.RAM.step, live, fetch]
  rw [run_add, step, PMF.pure_bind, run_halted _ _ _ rfl]

/-- Even if the lengths of the two observed paths were chosen independently,
a pure live return at the end of the program determines the other one. -/
theorem return_unique (path : run P k s = PMF.pure t) (live : t.halted = false)
    (stop : t.pc = P.length) (other : u ∈ (run P j s).support) (alive : u.halted = false)
    (endPC : u.pc = P.length) : u = t := by
  rcases lt_trichotomy k j with lt | rfl | gt
  · obtain ⟨n, eq⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j from lt)
    rw [eq, Nat.add_assoc, run_add, path, PMF.pure_bind, past_return stop live,
      PMF.mem_support_pure_iff] at other
    rw [other] at alive
    contradiction
  · rwa [path, PMF.mem_support_pure_iff] at other
  · obtain ⟨n, eq⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k from gt)
    have support : {u with halted := true} ∈ (run P k s).support := by
      rw [eq, Nat.add_assoc, run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨u, other, by
        rw [past_return endPC alive, PMF.mem_support_pure_iff]⟩
    rw [path, PMF.mem_support_pure_iff] at support
    rw [← support] at live
    contradiction

/-- A necessary condition for *any* exact raw-copy implementation at zero
placement with empty continuation. No frame, read or clock bound is assumed. -/
def HeaderCorrect (P : Program) : Prop :=
  ∀ (xs : List ℕ) (m : Memory), Input 260 257 2 two xs m →
    ∃ k t, run P k (init m) = PMF.pure t ∧ t.halted = false ∧ t.pc = P.length ∧
      t.mem 257 = ↑(copied 2 xs.length (two 0))

theorem short_header : copied 2 (history 0).length (two 0) = 0 := by
  simp [copied, Valid, history, two]

theorem long_header (B : ℕ) : copied 2 (history (2^B)).length (two 0) = 2 := by
  have h : 0 < 2^B := by positivity
  simp [copied, Valid, history, two]

/-- On a journal of length 1 + 2^B, a live return satisfying the raw
contract must have elapsed time greater than B, for every B at least two. -/
theorem journal_lower_bound (correct : HeaderCorrect P) {B : ℕ} (hb : 2 ≤ B)
    (path : run P k (init (sample (2^B))) = PMF.pure t)
    (live : t.halted = false) (stop : t.pc = P.length) :
    B < t.time := by
  by_contra! cost
  obtain ⟨_, a, runA, liveA, pcA, headerA⟩ := correct _ _ (sample_input 0)
  obtain ⟨_, b, runB, liveB, pcB, headerB⟩ := correct _ _ (sample_input (2^B))
  have member : t ∈ (run P k (init (sample (2^B)))).support := by
    rw [path, PMF.mem_support_pure_iff]
  have eq := return_unique runB liveB pcB member live stop
  have link : Affordable B (init (sample (2^B))).mem (init (sample 0)).mem :=
    indistinguishable B
  have samePC (m u : Memory) : (init m).pc = (init u).pc := rfl
  obtain ⟨y, hy, ly, py, matchMem⟩ := match_run link (samePC _ _) rfl member live cost
  have same := return_unique runA liveA pcA hy ly (py.symm.trans stop)
  rw [same, eq] at matchMem
  rw [short_header, Nat.cast_zero] at headerA
  rw [long_header, Nat.cast_ofNat] at headerB
  have cheap : bits (b.mem 257) ≤ B := by rw [headerB]; exact hb
  have out := matchMem 257 cheap
  omega

/-- A constant multiplying only `copyScale` is impossible without additional
control of the journal. Both witnesses have F=260, out=257, capacity two,
the same sparse guest and the same entry PC. -/
theorem no_uniform_copy_bound (P : Program) (C : ℕ) :
    ¬ (∀ (xs : List ℕ) (m : Memory), Input 260 257 2 two xs m →
      ∃ k t, run P k (init m) = PMF.pure t ∧ t.halted = false ∧ t.pc = P.length ∧
        t.mem 257 = ↑(copied 2 xs.length (two 0)) ∧
        t.time ≤ C * copyScale 260 0 2 xs.length two) := by
  intro uniform
  have correct : HeaderCorrect P := by
    intro xs m input
    obtain ⟨k, t, run, live, stop, header, _⟩ := uniform xs m input
    exact ⟨k, t, run, live, stop, header⟩
  let B := 2 + C * copyScale 260 0 2 2 two
  have hb : 2 ≤ B := Nat.le_add_right ..
  obtain ⟨k, t, path, live, stop, _, bound⟩ := uniform _ _ (sample_input (2^B))
  have lower := journal_lower_bound correct hb path live stop
  have len : 2 ≤ (history (2^B)).length := by
    have h : 0 < 2^B := by positivity
    simp only [history, List.length_cons, List.length_replicate]
    omega
  have eq : copyScale 260 0 2 (history (2^B)).length two = copyScale 260 0 2 2 two := by
    rw [copyScale, copyScale, min_eq_left len, min_self]
  rw [eq] at bound
  exact lower.not_ge (bound.trans (Nat.le_add_left ..))

theorem export_header_correct : HeaderCorrect (code 0) := by
  intro xs m input
  have pl : Placed (code 0) 0 (code 0) := by intro i _; rw [Nat.zero_add]
  obtain ⟨t, r⟩ := run_export (pc := 0) (s := init m) rfl rfl pl input.regs input.image input.dst
    input.limit input.low input.room
  exact ⟨_, t, r.path.run_eq, r.path.live, by rw [r.stop, Nat.zero_add], r.result.header⟩

end CVPRelease.Export
