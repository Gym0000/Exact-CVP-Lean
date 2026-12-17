import ExactCVP.ReleaseGaussRAMBlocks

/-!
# Composing the fixed coin program

Both recursive library calls, the doubling loop, and both sides of the
comparison use the very same window. The inactive return has a stronger
two-cell frame and takes exactly six instructions.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series
open RSA.Machine.Primitives

variable {W : Window} {m : Memory} {w h : ℕ} {x y : ℤ}

/-- The whole active path, including the actual Machin computation. -/
theorem active_runs (room : ctl < W.hi) (wide : width (w+h) ≤ (W.env 0).width)
    (a : Inputs m h x y) (hx : 0 ≤ x) (hy : 0 < y) (bx : bits x ≤ w) (by' : bits y ≤ w) :
    Runs W activeText m (activeTicks h) writes
      (ExpLoop.Result (scaledNum h x) (scaledDen h y) (terms h) h) := by
  have args := (argWidth_le _).trans wide
  have small := (small_le _).trans args
  apply (precision_runs room (by omega : h+1 ≤ (W.env 0).width) a.precision).seq_same
  intro u fr j
  have piRun := AtanLoop.piRatio_run_of_width room ((pi_le w h).trans args) j
  have pairRun : Runs W AtanLoop.piText u (AtanLoop.piTicks (precision h)) writes
      (fun n => AtanLoop.PairAt n (piRatio (precision h))) :=
    piRun.mono pi_subset le_rfl (fun _ _ pair => pair)
  apply pairRun.seq_same
  intro v fr' pair
  have input := a.frame (fr.trans fr')
  apply (prepare_runs room args input bx by' pair).seq_same
  intro z _ params
  obtain ⟨hu, hv⟩ := scaled_sign h hx hy
  have size := input_bits h bx by'
  have expRun := ExpLoop.runs room ((exp_le w h).trans wide) params hu hv size (series_bound size)
  exact expRun.mono exp_subset le_rfl (fun _ _ out => out)

/-- Equality goes through the nonpositive branch. The skipped text is
still present at its full size in the placing program. -/
theorem cutoff_exact (room : ctl < W.hi) (wide : argWidth (w+h) ≤ (W.env 0).width)
    (a : Inputs m h x y) (bx : bits x ≤ w) (by' : bits y ≤ w) (ge : (h : ℤ)*y ≤ x) :
    ExpLoop.Exact W text m 6 cutoffWrites (fun n => n 20 = 0 ∧ n 256 = 1) := by
  apply (test_exact room wide a bx by').seq (j := 1+1+2) (Finset.Subset.refl _)
    (Finset.Subset.refl _)
  intro u _ difference
  have off : ¬ 0 < u 20 := by rw [difference]; omega
  have word : bits (u 20) ≤ (W.env 0).width := by
    rw [difference]
    exact (guard_bits h bx by').trans wide
  obtain ⟨v, path, zero, frame, pre⟩ := zero_exact (m := u) room
  have branch := (show Build.Trace W cutoffWrites zeroText u v 1 from ⟨path, frame, pre⟩).ifNonpos
    (r := r[20]) (a := activeText) off room word (by simp [cutoffWrites, show ctl = 256 from rfl])
  refine ⟨_, branch.steps, ?_, branch.frame, branch.writes⟩
  simp [Finsupp.update_apply, zero, show ctl = 256 from rfl]

/-- On the positive side of the comparison the branch costs one jump.
The exponential routine leaves all four of its parameters available. -/
theorem below_runs (room : ctl < W.hi) (wide : width (w+h) ≤ (W.env 0).width)
    (a : Inputs m h x y) (hx : 0 ≤ x) (hy : 0 < y) (bx : bits x ≤ w) (by' : bits y ≤ w)
    (lt : x < (h : ℤ)*y) :
    Runs W text m (ticks h) writes
      (ExpLoop.Result (scaledNum h x) (scaledDen h y) (terms h) h) := by
  have args := (argWidth_le _).trans wide
  have start : Runs W (block testOps) m 2 writes (fun n => n 20 = (h : ℤ)*y - x) :=
    (test_exact room args a bx by').runs.mono cutoff_subset le_rfl (fun _ _ out => out)
  rw [ticks_eq]
  apply start.seq_same
  intro u fr difference
  have on : 0 < u 20 := by rw [difference]; omega
  have word : bits (u 20) ≤ (W.env 0).width := by
    rw [difference]
    exact (guard_bits h bx by').trans args
  obtain ⟨v, n, path, bound, out, frame, pre⟩ := active_runs room wide (a.frame fr) hx hy bx by'
  have branch := (show Build.Trace W writes activeText u v n from ⟨path, frame, pre⟩).ifPos
    (r := r[20]) (b := zeroText) on room word
  exact ⟨_, _, branch.steps, Nat.add_le_add_left bound 1, out, branch.frame, branch.writes⟩

/-- Contract on the returned memory. All numerical statements refer
to the actual signed word in cell 20. -/
structure Result (h : ℕ) (x y : ℤ) (n : Memory) : Prop where
  inputs : Inputs n h x y
  answer : n 20 = (Series.coin h x y : ℤ)
  cutoff : (h : ℤ)*y ≤ x → n 20 = 0
  active : x < (h : ℤ)*y → ExpLoop.Result (scaledNum h x) (scaledDen h y) (terms h) h n
  control : n 256 = 1
  lower : 0 ≤ n 20
  upper : n 20 ≤ (2 : ℤ)^h
  outputBits : bits (n 20) ≤ h+1
  error : |(n 20 : ℝ) / 2^h - Real.exp (-Real.pi * (x : ℝ) / y)| ≤ (1/2 : ℝ)^h

theorem result_of_coin {n : Memory} (a : Inputs n h x y) (hx : 0 ≤ x) (hy : 0 < y)
    (ans : n 20 = (Series.coin h x y : ℤ)) (ctrl : n 256 = 1)
    (active : x < (h : ℤ)*y → ExpLoop.Result (scaledNum h x) (scaledDen h y) (terms h) h n) :
    Result h x y n := by
  obtain ⟨bound, error⟩ := Series.coin_spec h hx hy
  refine ⟨a, ans, ?_, active, ctrl, ?_, ?_, ?_, ?_⟩
  · intro ge
    rw [ans, Series.coin, ite_eq_left (show Int.ofNat h * y ≤ x from ge), Nat.cast_zero]
  · rw [ans]
    exact Int.natCast_nonneg _
  · rw [ans]
    exact_mod_cast bound
  · rw [ans]
    exact (Nat.size_le_size bound).trans_eq Nat.size_pow
  · rw [ans, Int.cast_natCast, mul_div_assoc]
    exact error

/-- Caller-supplied window version. The width and the step bound depend
only on external sizes. No series field or scratch hypotheses occur. -/
theorem runs_of_width (room : ctl < W.hi) (wide : width (w+h) ≤ (W.env 0).width)
    (a : Inputs m h x y) (hx : 0 ≤ x) (hy : 0 < y) (bx : bits x ≤ w) (by' : bits y ≤ w) :
    Runs W text m (ticks h) writes (Result h x y) := by
  rcases lt_or_ge x ((h : ℤ)*y) with lt | ge
  · apply (below_runs room wide a hx hy bx by' lt).result
    intro n fr out
    apply result_of_coin (a.frame fr) hx hy _ out.control (fun _ => out)
    rw [Series.coin, ite_eq_right (not_le.mpr (show x < Int.ofNat h * y from lt))]
    exact out.answer
  · have run := cutoff_exact room ((argWidth_le _).trans wide) a bx by' ge
    apply run.runs.mono cutoff_subset (by unfold ticks; omega)
    intro n fr out
    apply result_of_coin (a.frame (fr.mono cutoff_subset)) hx hy _ out.2
      (fun lt => False.elim (not_lt_of_ge ge lt))
    rw [Series.coin, ite_eq_left (show Int.ofNat h * y ≤ x from ge), Nat.cast_zero]
    exact out.1

end CVPRelease.GaussRAM
