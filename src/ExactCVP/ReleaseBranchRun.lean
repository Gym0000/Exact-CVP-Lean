import ExactCVP.ReleaseBranchParameters
import ExactCVP.ReleaseBranchTests

/-! # The fixed test as a returning fragment at arbitrary live placement -/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {m : Memory} {n : ℕ} {c : Schedule}

/-- No condition on cell 201, the scratch contents, or the word budget
is needed to reject zero. The only writes are the flag and the transfer. -/
theorem zero_run (room : 256 < W.hi) (rank : m 200 = 0) :
    Runs W branchText m 4 {30, 256} (fun u => u 30 = 0) := by
  have word : bits (m 200) ≤ (W.env 0).width := by rw [rank]; exact Nat.zero_le _
  apply take_no (r := r[200]) room word (by change ¬ 0 < m 200; omega) (by decide)
    (clear_run room (by decide))
  intro u _ hu
  simp [Finsupp.update_apply, hu]

theorem positive_run (room : 256 < W.hi) (wide : width n c.q ≤ (W.env 0).width)
    (qmin : 100000 ≤ c.q) (hn : 0 < n) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ)) :
    Runs W positiveText m (23 + 7 * logarithm n + 30) writes (Result c n) := by
  apply (parameters_run room wide qmin hn rank q).seq_same
  intro u frame vals
  exact decision_run room (by rw [width_eq] at wide; omega)
    ((preserved frame le_rfl (by decide)).trans rank) vals

/-- Uniform running time in real instruction counts, including the guard,
length loop, compiler transfers, both cutoffs, and all five comparisons. -/
theorem branch_run (room : 256 < W.hi) (wide : width n c.q ≤ (W.env 0).width)
    (qmin : 100000 ≤ c.q) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ)) :
    Runs W branchText m (ticks n) writes (Result c n) := by
  by_cases hn : 0 < n
  · have word : bits (m 200) ≤ (W.env 0).width := by
      rw [rank, Setup.bits_nat]
      rw [width_eq] at wide
      omega
    have on : 0 < m 200 := by omega
    have run := take_yes (r := r[200]) (no := clearFlag) room word on
      (positive_run room wide qmin hn rank q)
    exact run.mono (Finset.Subset.refl _) (by rw [ticks_eq]; have := log_le n; omega)
      (fun _ _ h => h)
  · obtain rfl : n = 0 := by omega
    have sub : ({30, 256} : Finset ℕ) ⊆ writes := by
      intro i hi
      simp only [writes, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton] at *
      omega
    apply (zero_run room rank).mono sub (by rw [ticks_eq]; omega)
    intro u _ hu
    exact ⟨by simpa [Regime.main] using hu, fun h => (Nat.lt_irrefl 0 h).elim⟩

/-- The pointer field has no operational use in this register-only window. -/
def window (n q : ℕ) : Window := ⟨258, 257, width n q, by decide⟩

/-- A concrete window eliminates all capacity and width hypotheses. -/
theorem run_fixed (qmin : 100000 ≤ c.q) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ)) :
    Runs (window n c.q) branchText m (ticks n) writes (Result c n) :=
  branch_run (show 256 < 257 by decide) (by simp [Window.env, window]; omega) qmin rank q

/-- Explicit logarithmic RAM charge. The caller pays for the bits of
absolute jump targets as well as the data words. -/
def charge (n q limit : ℕ) :=
  let a := ScalarBounds.bits (max 257 limit)
  (1 + 3*a + Nat.pow (width n q + a + 2 + 1) 2) * ticks n

theorem charge_eq (n q limit : ℕ) :
    charge n q limit = (window n q).unit limit * ticks n := by
  unfold charge
  rw [ScalarBounds.bits_eq_size]
  rfl

/-- A concrete execution interval in a caller program. The exact stopping
time is bounded by the budget. Every supported intermediate state agrees
with the caller outside the working cells, including the entire input bank. -/
theorem branch_placed {P : Program} {s : State} (qmin : 100000 ≤ c.q)
    (rank : s.mem 200 = (n : ℤ)) (q : s.mem 201 = (c.q : ℤ))
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered branchText) s.pc)) :
    ∃ k z, k ≤ ticks n ∧
      z.pc = s.pc + (lowered branchText).size ∧ z.halted = false ∧
      run P k s = PMF.pure z ∧ Result c n z.mem ∧ SameOutside writes s.mem z.mem ∧
      WritePrefix P s k writes ∧
      (∀ j ≤ k, ∀ u ∈ (run P j s).support, ∀ i, 200 ≤ i → i ≤ 255 → u.mem i = s.mem i) ∧
      LinkedBounds.PrefixBounds P s k 257
        (width n c.q + (max 257 z.pc).size + 2) ∧
      z.time ≤ s.time + charge n c.q z.pc ∧
      (WellFormed s → z.peak ≤ s.peak + 2 * charge n c.q z.pc) := by
  obtain ⟨u, k, path, budget, val, frame, pre⟩ := run_fixed qmin rank q
  obtain ⟨z, mem, pc, running, span⟩ := path s rfl
  have paid := span P live placed z.pc pc.ge
  have prefixWrites := pre P s rfl live placed
  have cost : z.time ≤ s.time + charge n c.q z.pc := by
    rw [charge_eq]
    exact paid.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ budget) _)
  refine ⟨k, z, budget, pc, running live, paid.run, mem.symm ▸ val, mem.symm ▸ frame,
    prefixWrites, ?_, paid.prefix, cost, ?_⟩
  · intro j hj v hv i lo hi
    exact preserved (prefixWrites.frame j hj v hv) lo hi
  · intro well
    have hz : z ∈ (run P k s).support := by simp [paid.run]
    have := peak_le_initial_plus_twice_elapsed P k s z well hz
    omega

#print axioms ticks
#print axioms width
#print axioms charge
#print axioms branch_run
#print axioms branch_placed

end CVPRelease.Branch
