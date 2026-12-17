import ExactCVP.ReleaseDigitRAMPrefixes

/-! # Exact per-instruction accounting and peak sparse space -/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (bits addressBits Memory State Instr Program run run_add
  deterministicState instructionCost space space_update_le)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered.Main (Window)

variable {W : Window} {L out n a d k : ℕ} {P : Program} {s z : State}
  {states : ℕ → State} {ops : ℕ → Instr}

/-- States and instructions of a single path in the surrounding program.
The fetch at each tick and every intermediate PMF are part of the witness. -/
structure Ledger (P : Program) (s z : State) (k : ℕ)
    (states : ℕ → State) (ops : ℕ → Instr) : Prop where
  start : states 0 = s
  finish : states k = z
  path : ∀ j ≤ k, run P j s = PMF.pure (states j)
  live : ∀ j < k, (states j).halted = false
  fetch : ∀ j < k, P[(states j).pc]? = some (ops j)
  next : ∀ j < k, states (j+1) = deterministicState (states j) (ops j)

private theorem pure_eq {v u : State} (eq : PMF.pure v = PMF.pure u) : v = u := by
  apply (PMF.mem_support_pure_iff _ _).mp
  rw [← eq]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

theorem WordTrace.ledger (tr : WordTrace P s k d) (done : run P k s = PMF.pure z) :
    ∃ states ops, Ledger P s z k states ops := by
  induction k generalizing s with
  | zero =>
    refine ⟨fun _ => s, fun _ => .halt, rfl, pure_eq done, ?_, ?_, ?_, ?_⟩
    · intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      rfl
    all_goals intro j hj; omega
  | succ k ih =>
    obtain ⟨live, op, fetch, det, _⟩ :=
      tr 0 (Nat.succ_pos _) s ((PMF.mem_support_pure_iff _ _).mpr rfl)
    let u := deterministicState s op
    have split (j : ℕ) : run P (j+1) s = run P j u := by
      rw [Nat.add_comm, run_add, det, PMF.pure_bind]
    have tail : WordTrace P u k d := by
      intro j hj v hv
      exact tr (j+1) (by omega) v (by rwa [split])
    rw [split] at done
    obtain ⟨q, ins, h⟩ := ih tail done
    refine ⟨fun j => Nat.casesOn j s q, fun j => Nat.casesOn j op ins,
      rfl, h.finish, ?_, ?_, ?_, ?_⟩
    · rintro (_ | j) hj
      · rfl
      rw [split]
      exact h.path j (by omega)
    · rintro (_ | j) hj
      · exact live
      exact h.live j (by omega)
    · rintro (_ | j) hj
      · exact fetch
      exact h.fetch j (by omega)
    · rintro (_ | j) hj
      · exact h.start
      exact h.next j (by omega)

theorem Ledger.support (h : Ledger P s z k states ops) {j : ℕ} (hj : j ≤ k) :
    states j ∈ (run P j s).support := by
  rw [h.path j hj]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

/-- Exact charges on every prefix, evaluated before the corresponding write. -/
theorem Ledger.time (h : Ledger P s z k states ops) (j : ℕ) (hj : j ≤ k) :
    (states j).time = s.time +
      ∑ i ∈ Finset.range j, instructionCost (states i).mem (ops i) := by
  induction j with
  | zero => simp [h.start]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ← ih (by omega), h.next j hj]
    rfl

/-- Sparse memory may shrink when a word becomes zero. For a bound on
growth we need pay only for the new entries in the write footprint. -/
theorem space_of_changes {m u : Memory} {b : ℕ} (E : Finset ℕ)
    (h : ∀ x, u x = m x ∨ x ∈ E ∧ addressBits x ≤ b ∧ bits (u x) ≤ d) :
    space u ≤ space m + E.card * (b+d+1) := by
  induction E using Finset.induction_on generalizing u with
  | empty =>
    have eq : u = m := by ext x; simpa using h x
    simp [eq]
  | @insert x E fresh ih =>
    have rest : space (u.update x (m x)) ≤ space m + E.card * (b+d+1) := by
      apply ih
      intro y
      by_cases eq : y = x
      · simp [eq]
      simpa [Finsupp.update_apply, eq] using h y
    rw [Finset.card_insert_of_notMem fresh, Nat.succ_mul]
    rcases h x with same | ⟨_, addr, word⟩
    · rw [← same, Finsupp.update_self] at rest
      omega
    · have add := space_update_le (u.update x (m x)) x (u x)
      rw [Finsupp.update_idem, Finsupp.update_self] at add
      omega

def extraSpace (out n a : ℕ) := (n+10) * ((high out n).size + dataBits out n a + 1)

theorem Execution.prefix_space (e : Execution W L out n a P s z)
    (sep : Separate out n) (tr : WordTrace P s (ticks n) (dataBits out n a))
    (j : ℕ) (hj : j ≤ ticks n) (v : State) (hv : v ∈ (run P j s).support) :
    space v.mem ≤ space s.mem + extraSpace out n a := by
  unfold extraSpace
  rw [← writes_card sep]
  apply space_of_changes
  intro x
  by_cases hit : x ∈ writes out n
  · rcases tr.changed j hj v hv x with old | small
    · exact .inl old
    · refine .inr ⟨hit, ?_, small⟩
      rw [mem_writes] at hit
      exact Nat.size_le_size (show x ≤ high out n by unfold high; omega)
  · exact .inl (e.preserved j hj v hv x hit)

theorem Execution.peak_bound (e : Execution W L out n a P s z)
    (sep : Separate out n) (tr : WordTrace P s (ticks n) (dataBits out n a))
    (h : Ledger P s z (ticks n) states ops) :
    z.peak ≤ max s.peak (space s.mem + extraSpace out n a) := by
  suffices ∀ j ≤ ticks n, (states j).peak ≤ max s.peak (space s.mem + extraSpace out n a) by
    rw [← h.finish]
    exact this _ le_rfl
  intro j hj
  induction j with
  | zero => rw [h.start]; exact le_max_left ..
  | succ j ih =>
    have bound := e.prefix_space sep tr (j+1) hj _ (h.support hj)
    rw [h.next j hj] at bound ⊢
    exact max_le (ih (by omega)) (bound.trans (le_max_right ..))

/-- A complete resource witness for the same state and exact fuel as the
functional contract. The old memory and peak are charged only as inherited. -/
structure Resources (out n a : ℕ) (P : Program) (s z : State) : Prop where
  words : WordTrace P s (ticks n) (dataBits out n a)
  cost : ∃ states ops, Ledger P s z (ticks n) states ops ∧
    z.time = s.time + ∑ j ∈ Finset.range (ticks n), instructionCost (states j).mem (ops j)
  peak : z.peak ≤ max s.peak (space s.mem + extraSpace out n a)
  memory : ∀ j ≤ ticks n, ∀ v ∈ (run P j s).support,
    space v.mem ≤ space s.mem + extraSpace out n a

theorem Execution.resources (e : Execution W L out n a P s z) (sep : Separate out n)
    (args : Args out n a s.mem) (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    Resources out n a P s z := by
  have tr := word_safe sep args P s rfl live code
  obtain ⟨q, ins, h⟩ := tr.ledger e.span.run
  have cost := h.time _ le_rfl
  rw [h.finish] at cost
  exact ⟨tr, ⟨q, ins, h, cost⟩, e.peak_bound sep tr h, e.prefix_space sep tr⟩

#print axioms WordTrace.ledger
#print axioms Ledger.time
#print axioms Execution.resources

end CVPRelease.DigitRAM
