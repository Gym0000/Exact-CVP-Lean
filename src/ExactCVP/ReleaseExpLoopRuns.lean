import ExactCVP.ReleaseExpLoopBlocks

/-!
# Counted loop and returning executions

The induction uses the actual remaining count and keeps the completed
index as a separate parameter. The compiler writes 1 to cell 256 both
on a back edge and on the exit transfer.
-/

namespace CVPRelease.ExpLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series

/-- All seven possibly overwritten cells have specified contents at exit. -/
structure SumResult (u v : ℤ) (k h : ℕ) (m : Memory) extends Head u v k h k 0 m where
  control : m 256 = 1

/-- The complete result accounts for the output, the four unreduced fields,
the increment, the doubled divisor and the control cell. -/
structure Result (u v : ℤ) (k h : ℕ) (m : Memory) extends
    Rounded h (partialSum u v k) m where
  inputs : Inputs m u v k h
  one : m 25 = 1
  control : m 256 = 1

variable {W : Window} {m : Memory} {u v : ℤ} {k h i j b w : ℕ}

theorem loop_exact (room : 256 < W.hi) (wide : max w b ≤ (W.env 0).width)
    (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) (s : Head u v k h i j m) :
    Exact W loopText m (10 * j + 3) sumWrites (SumResult u v k h) := by
  have ctrl : ctl ∈ sumWrites := by simp [show ctl = 256 from rfl]
  induction j generalizing i m with
  | zero =>
    have eq : i = k := s.total
    subst i
    have off : ¬ 0 < m (26 : Fin 256).val := by
      change ¬ 0 < m 26
      rw [s.remaining]
      omega
    have word : bits (m (26 : Fin 256).val) ≤ (W.env 0).width := by
      change bits (m 26) ≤ _
      rw [s.remaining]
      exact Nat.zero_le _
    refine ⟨m.update ctl 1, Steps.whileDone off room word,
      ⟨s.control, ?_⟩, (SameOutside.refl sumWrites m).update ctrl 1,
      prefixIn_whileDone off ctrl⟩
    change (m.update 256 1) 256 = 1
    simp
  | succ j ih =>
    have on : 0 < m (26 : Fin 256).val := by
      change 0 < m 26
      rw [s.remaining]
      omega
    have word : bits (m (26 : Fin 256).val) ≤ (W.env 0).width := by
      change bits (m 26) ≤ _
      rw [s.remaining]
      have hj : j + 1 ≤ k := s.total ▸ Nat.le_add_left _ _
      exact (counter_bits hj size.count).trans ((le_max_left w b).trans wide)
    obtain ⟨n, body, next, frame, wr⟩ := step_exact room wide hu hv size bound s
    obtain ⟨p, tail, result, rest, wr'⟩ := ih next.control
    rw [show 10 * (j+1) + 3 = 1 + 7 + 2 + (10 * j + 3) by omega]
    exact ⟨p, Steps.whileMore on room word body tail, result,
      (frame.update ctrl 1).trans rest, prefixIn_whileMore on ctrl body wr wr'⟩

theorem sum_exact (room : 256 < W.hi) (wide : max w b ≤ (W.env 0).width)
    (x : Inputs m u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) :
    Exact W sumText m (sumTicks k) sumWrites (SumResult u v k h) := by
  have start := init_exact room ((le_max_left w b).trans wide) x size
  rw [show sumTicks k = 6 + (10 * k + 3) by unfold sumTicks; omega]
  exact start.seq (Finset.Subset.refl _) (Finset.Subset.refl _)
    (fun _ _ s => loop_exact room wide hu hv size bound s)

/-- The four logical fields are in cells 21 through 24 after exactly 10k+9 steps. -/
theorem sum_runs (room : 256 < W.hi) (wide : max w b ≤ (W.env 0).width)
    (x : Inputs m u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) :
    Runs W sumText m (sumTicks k) sumWrites (SumResult u v k h) :=
  (sum_exact room wide x hu hv size bound).runs

theorem roundWrites_sub : ({20, 26} : Finset ℕ) ⊆ writes := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_writes]
  omega

/-- Exact trace of the whole fixed fragment. No sign fact about the final
fraction is assumed by the caller. -/
theorem exact_run (room : 256 < W.hi) (wide : w + b + 1 ≤ (W.env 0).width)
    (x : Inputs m u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) :
    Exact W text m (ticks k) writes (Result u v k h) := by
  have sum := sum_exact room (by omega : max w b ≤ (W.env 0).width) x hu hv size bound
  have valid := partialSum_valid hu hv k
  rw [show ticks k = sumTicks k + 4 by rfl]
  refine sum.seq sumWrites_sub roundWrites_sub ?_
  intro n _ s
  obtain ⟨p, path, rounded, frame, wr⟩ :=
    round_exact room wide s.inputs.dyadic size.dyadic s.fields (bound k le_rfl)
      valid.positive valid.dominates
  exact ⟨p, path, ⟨rounded, s.inputs.frame (frame.mono roundWrites_sub),
    (frame 25 (by simp)).trans s.one, (frame 256 (by simp)).trans s.control⟩, frame, wr⟩

/-- Library interface to the rounded sum. The final quotient is in cell 20. -/
theorem runs (room : 256 < W.hi) (wide : w + b + 1 ≤ (W.env 0).width)
    (x : Inputs m u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) :
    Runs W text m (ticks k) writes (Result u v k h) :=
  (exact_run room wide x hu hv size bound).runs

theorem SumResult.scratch (s : SumResult u v k h m) (bound : SeriesBound b u v k) :
    ∀ a ∈ sumWrites, bits (m a) ≤ b := by
  have one : bits (1 : ℤ) ≤ b := (bound 0 (Nat.zero_le _)).num
  have f := bound k le_rfl
  intro a ha
  rw [mem_sumWrites] at ha
  rcases ha with rfl | limits
  · rw [s.control]; exact one
  obtain ⟨lo, hi⟩ := limits
  interval_cases a
  · rw [s.fields.num]; exact f.num
  · rw [s.fields.den]; exact f.den
  · rw [s.fields.power]; exact f.power
  · rw [s.fields.index]; exact f.index
  · rw [s.one]; exact one
  · rw [s.remaining]; exact Nat.zero_le _

theorem Result.scratch (s : Result u v k h m) (bound : SeriesBound b u v k) :
    ∀ a ∈ writes, bits (m a) ≤ max (h+1) (b+1) := by
  have f := bound k le_rfl
  have one : bits (1 : ℤ) ≤ max (h+1) (b+1) := by change 1 ≤ _; omega
  have small : b ≤ max (h+1) (b+1) := by omega
  intro a ha
  rw [mem_writes] at ha
  rcases ha with rfl | limits
  · rw [s.control]; exact one
  obtain ⟨lo, hi⟩ := limits
  interval_cases a
  · exact s.outputBits.trans (le_max_left ..)
  · rw [s.fields.num]; exact f.num.trans small
  · rw [s.fields.den]; exact f.den.trans small
  · rw [s.fields.power]; exact f.power.trans small
  · rw [s.fields.index]; exact f.index.trans small
  · rw [s.one]; exact one
  · rw [s.divisor, two_mul]
    exact (bits_add_bound _ _ f.num f.num).trans (le_max_right ..)

end CVPRelease.ExpLoop
