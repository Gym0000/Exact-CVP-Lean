import ExactCVP.ReleaseVerdictTail

/-!
# Paying for the two signed words and the journal on every trial

The old guest peak pays for both word widths together, including malformed
replies. The chronological journal is charged at most twice its original
potential in addition to the loop overhead.
-/

namespace CVPRelease.Verdict

open LinftySVP.Algorithm Guest Simulation CVPRelease.Flow

/-- Both cells count only once in sparse storage. A missing cell is zero
and contributes zero bits even though its address is absent from support. -/
theorem reply_bits_le_space (g : Memory) : bits (g 0) + bits (g 1) ≤ space g := by
  let cells : Finset ℕ := {0, 1}
  calc
    _ = ∑ a ∈ cells, bits (g a) := by simp [cells]
    _ ≤ ∑ a ∈ cells ∪ g.support, bits (g a) :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ g.support, bits (g a) := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro a _ ha
      rw [Finsupp.notMem_support_iff.mp ha]
      rfl
    _ ≤ space g := by
      change _ ≤ ∑ a ∈ g.support, (addressBits a + bits (g a) + 1)
      exact Finset.sum_le_sum fun a _ => by omega

theorem reply_bits_le_peak {s : State} (well : WellFormed s) :
    bits (s.mem 0) + bits (s.mem 1) ≤ s.peak :=
  (reply_bits_le_space s.mem).trans well

theorem run_wellFormed (P : Program) (k : ℕ) {s t : State} (well : WellFormed s)
    (ht : t ∈ (run P k s).support) : WellFormed t := by
  induction k generalizing s with
  | zero =>
    obtain rfl : t = s := (PMF.mem_support_pure_iff ..).mp ht
    exact well
  | succ k ih =>
    obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff ..).mp ht
    exact ih (step_wellFormed P s u well hu) ht

theorem execute_reply_bits {G : Program} {x : List Bool} {k : ℕ} {t : State}
    (ht : t ∈ (execute G x k).support) : bits (t.mem 0) + bits (t.mem 1) ≤ t.peak :=
  reply_bits_le_peak (run_wellFormed G k (init_wellFormed (loadBits x)) ht)

theorem overhead_mono (F pc : ℕ) {n j : ℕ} (le : n ≤ j) :
    overhead F pc n ≤ overhead F pc j := by
  unfold overhead
  have h : addressBits n ≤ addressBits j := Nat.size_le_size le
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

/-- A common fuel bound for the invocation and its variable-length tail. -/
def fuel (n T : ℕ) : ℕ := stride * (T+1) + steps (n + (T+1))

/-- A uniform time allowance using the already certified invocation cost,
the two-cell read and ordinary loop overhead. -/
def allowance (F base n T : ℕ) (xs : List ℕ) : ℕ :=
  2 * Invoke.allowance F base n T xs + (362 + 4 * addressBits F + 7 * T) +
    overhead F (boundary base n) (xs.length + (T+1))

variable {H G : Program} {F base T : ℕ} {s t : State} {x : List Bool} {xs : List ℕ}
  {total : Memory → Prop} {μ : PMF (Exit Mark)} {y : Exit Mark}

theorem contract_reply_bits (h : Invoke.Contract H G F base s x xs T total μ)
    (hy : y ∈ μ.support) :
    bits (y.value.guest.mem 0) + bits (y.value.guest.mem 1) ≤ T := by
  have member : result y ∈ (execute G x (T+1)).support := by
    rw [← h.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩
  obtain ⟨_, _, _, _, peak, _⟩ := h.returned y hy
  exact (execute_reply_bits member).trans peak

/-- The host clock is monotone along the very path in the invocation
contract. This permits paying twice for the log without doubling the
initial host clock. -/
theorem contract_elapsed (h : Invoke.Contract H G F base s x xs T total μ)
    (hy : y ∈ μ.support)
    (tail : TailRun H (boundary base G.length) F y.value.guest.mem y.value.journal y.state t) :
    t.time ≤ s.time + allowance F base G.length T xs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, len, cost, _⟩ := h.returned y hy
  have mono := FasterSVP.RAM.run_time_mono H _ s y.state (h.physical.physical y hy)
  have bitsBound := contract_reply_bits h hy
  have loop := overhead_mono F (boundary base G.length) len
  have linear := bill_linear F (boundary base G.length) y.value.guest.mem y.value.journal
  rw [tail.time, allowance]
  unfold readBudget at linear
  omega

#print axioms execute_reply_bits
#print axioms contract_elapsed

end CVPRelease.Verdict
