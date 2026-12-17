import ExactCVP.ReleaseAttemptPrepare

/-!
# Both strict comparisons

A false test costs three control instructions, including the jump past
the positive arm. Neither rejection needs a preinitialized status word.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open RSA.Machine.Primitives
open ExpLoop (Exact)

def invalidWrites : Finset ℕ := {20, 242, 256}
def finishWrites : Finset ℕ := {21, 242, 256}

theorem invalid_subset : invalidWrites ⊆ writes := by
  intro a ha
  simp only [invalidWrites, Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_writes]
  omega

theorem finish_subset : finishWrites ⊆ writes := by
  intro a ha
  simp only [finishWrites, Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_writes]
  omega

variable {W : Window} {m : Memory} {q c : ℚ} {p i u j t : ℕ} {k : ℤ}

theorem gate_exact (room : ctl < W.hi) (a : Header m q c p) (r : Words m i u)
    (g : GateBits q c p i (W.env 0).width) :
    Exact W (block gateOps) m 1 invalidWrites (fun n => n 20 = (count q c p : ℤ) - i) := by
  change 256 < W.hi at room
  apply Exact.of_block gateOps
  · simp [gateOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, a.cells, r.index, g.cells, g.index]
    omega
  · simp [gateOps, writesIn, Named.Op.lower, Op.writeAddress, invalidWrites]
  · simp [gateOps, evalBlock, Named.Op.lower, Op.eval, a.cells, r.index]

theorem reject_exact {E : Finset ℕ} (room : ctl < W.hi) (status : 242 ∈ E) :
    Exact W rejectText m 1 E (fun n => n 242 = 0) := by
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  change 256 < W.hi at room
  apply Exact.of_block [.const r[242] 0]
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, zero]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, status]
  · simp [evalBlock, Named.Op.lower, Op.eval]

theorem accept_exact (room : ctl < W.hi) :
    Exact W acceptText m 1 {242} (fun n => n 242 = 1) := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := AtanLoop.literal_word room (n := 1) (by decide)
  change 256 < W.hi at room
  apply Exact.of_block [.const r[242] 1]
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, one]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · simp [evalBlock, Named.Op.lower, Op.eval]

/-- The same negative arm serves an invalid index and an unsuccessful coin. -/
theorem reject_branch {E : Finset ℕ} {r : Fin 256} {yes : Text}
    (room : ctl < W.hi) (status : 242 ∈ E) (ctrl : ctl ∈ E) (off : ¬ 0 < m r.val)
    (word : bits (m r.val) ≤ (W.env 0).width) :
    Exact W (.ifPos r yes rejectText) m 4 E (fun n => n 242 = 0 ∧ n 256 = 1) := by
  obtain ⟨v, path, zero, fr, pre⟩ := reject_exact (m := m) room status
  have tr := (show Build.Trace W E rejectText m v 1 from ⟨path, fr, pre⟩).ifNonpos
    (a := yes) off room word ctrl
  exact ⟨_, tr.steps, by simp [Finsupp.update_apply, show ctl = 256 from rfl, zero],
    tr.frame, tr.writes⟩

/-- The invalid path neither reads the coin word nor executes a proposal.
Its only writes are the signed difference, the status and the control cell. -/
theorem invalid_exact (room : ctl < W.hi) (a : Header m q c p) (r : Words m i u)
    (g : GateBits q c p i (W.env 0).width) (bad : count q c p ≤ i) :
    Exact W text m 5 invalidWrites (fun n => n 242 = 0 ∧ n 256 = 1) := by
  apply (gate_exact room a r g).seq (j := 4) (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro n _ diff
  exact reject_branch (r := r[20]) room (by simp [invalidWrites])
    (by simp [invalidWrites, show ctl = 256 from rfl])
    (show ¬ 0 < n 20 by rw [diff]; omega) (show bits (n 20) ≤ _ by rw [diff]; exact g.guard)

theorem compare_exact (room : ctl < W.hi) (wide : j+2 ≤ (W.env 0).width)
    (ticket : m 20 = (t : ℤ)) (coin : m 241 = (u : ℤ)) (ht : t ≤ 2^j) (hu : u < 2^j) :
    Exact W (block compareOps) m 1 {21} (fun n => n 21 = (t : ℤ) - u) := by
  have bt : addressBits t ≤ (W.env 0).width :=
    ((Nat.size_le_size ht).trans_eq Nat.size_pow).trans (by omega)
  have bu : addressBits u ≤ (W.env 0).width := (Nat.size_le.mpr hu).trans (by omega)
  change 256 < W.hi at room
  apply Exact.of_block compareOps
  · simp [compareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, ticket, coin, bt, bu]
    omega
  · simp [compareOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [compareOps, evalBlock, Named.Op.lower, Op.eval, ticket, coin]

def finishSteps (t u : ℕ) : ℕ := if u < t then 3 else 5

theorem finish_le (t u : ℕ) : finishSteps t u ≤ 5 := by unfold finishSteps; split <;> decide

theorem finish_exact (room : ctl < W.hi) (wide : h p+2 ≤ (W.env 0).width)
    (ticket : m 20 = (t : ℤ)) (coin : m 241 = (u : ℤ)) (ht : t ≤ 2^h p) (hu : u < 2^h p)
    (value : m 243 = k) (ctrl : m 256 = 1) :
    Exact W finishText m (finishSteps t u) finishWrites
      (fun n => Answer n (if u < t then some k else none) ∧ n 256 = 1) := by
  have initial := compare_exact room wide ticket coin ht hu
  have wd := (comparison_bits ht hu).trans wide
  by_cases win : u < t
  · rw [finishSteps, ite_eq_left win, ite_eq_left win]
    apply initial.seq (j := 2) (F := {242}) (by simp [finishWrites]) (by simp [finishWrites])
    intro n fr diff
    have on : 0 < n 21 := by rw [diff]; omega
    have word : bits (n 21) ≤ (W.env 0).width := diff.symm ▸ wd
    obtain ⟨z, path, one, frame, pre⟩ := accept_exact (m := n) room
    have tr := (show Build.Trace W {242} acceptText n z 1 from
      ⟨path, frame, pre⟩).ifPos (r := r[21]) (b := rejectText) on room word
    refine ⟨z, tr.steps, ⟨⟨one, (frame 243 (by simp)).trans ((fr 243 (by simp)).trans value)⟩,
      ?_⟩, tr.frame, tr.writes⟩
    exact (frame 256 (by simp)).trans ((fr 256 (by simp)).trans ctrl)
  · rw [finishSteps, ite_eq_right win, ite_eq_right win]
    apply initial.seq (j := 4) (by simp [finishWrites]) (Finset.Subset.refl _)
    intro n _ diff
    exact reject_branch (r := r[21]) room (by simp [finishWrites])
      (by simp [finishWrites, show ctl = 256 from rfl])
      (show ¬ 0 < n 21 by rw [diff]; omega) (show bits (n 21) ≤ _ by rw [diff]; exact wd)

end CVPRelease.Attempt
