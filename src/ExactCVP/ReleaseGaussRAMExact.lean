import ExactCVP.ReleaseGaussRAMCount

/-!
# Exact return count for the fixed Gaussian coin

Track 201, 25 and 28 through each Machin pass, 26 and 25 through
doubling, and the difference between the term count and index through
the exponential sum. In particular a zero rounded answer on the positive
branch takes the full count.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series
open RSA.Machine.Primitives

variable {m : Memory} {k j h w : ℕ} {x y : ℤ}

theorem atan_count (count : m 201 = (k : ℤ)) :
    Counted AtanLoop.atanText m (AtanLoop.atanTicks k)
      (fun n => n 201 = (k : ℤ) ∧ n 210 = m 210) := by
  let I (i : ℕ) (u : Memory) := u 25 = (i : ℤ) ∧ u 28 = 1 ∧ u 201 = (k : ℤ) ∧ u 210 = m 210
  have start : Counted (block AtanLoop.initOps) m 10 (I k) := by
    apply Counted.of_block AtanLoop.initOps rfl
    simp [I, AtanLoop.initOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, count]
  rw [show AtanLoop.atanTicks k = 10 + (k*(9+3)+3) by unfold AtanLoop.atanTicks; omega]
  apply start.seq
  intro u ready
  apply Counted.countdown (I := I) (k := 9) ready (fun _ _ state => state.1)
  · rintro i v ⟨remaining, one, saved, input⟩
    apply Counted.of_block AtanLoop.stepOps rfl
    simp [I, AtanLoop.stepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      show ctl = 256 from rfl, remaining, one, saved, input]
  · rintro v ⟨_, _, saved, input⟩
    simp [show ctl = 256 from rfl, Finsupp.update_apply, saved, input]

theorem pi_count (input : m 202 = (j : ℤ)) :
    Counted AtanLoop.piText m (AtanLoop.piTicks j) (fun n => n 210 = m 210) := by
  let a := 2*(j+1)
  have start : Counted (block AtanLoop.firstOps) m 4
      (fun u => u 201 = (a : ℤ) ∧ u 210 = m 210) := by
    apply Counted.of_block AtanLoop.firstOps rfl
    simp [a, AtanLoop.firstOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, input, two_mul]
  rw [show AtanLoop.piTicks j = 4 + (AtanLoop.atanTicks a +
    (6 + (AtanLoop.atanTicks (a+1) + 8))) by
      unfold AtanLoop.piTicks AtanLoop.atanTicks a
      omega]
  apply start.seq
  rintro u ⟨left, hu⟩
  apply (atan_count left).seq
  rintro v ⟨saved, hv⟩
  have next : Counted (block AtanLoop.secondOps) v 6
      (fun n => n 201 = ((a+1 : ℕ) : ℤ) ∧ n 210 = m 210) := by
    apply Counted.of_block AtanLoop.secondOps rfl
    simp [AtanLoop.secondOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, saved, hv, hu]
  apply next.seq
  rintro n ⟨right, hn⟩
  apply (atan_count right).seq
  rintro z ⟨_, hz⟩
  apply Counted.of_block AtanLoop.combineOps rfl
  simp [AtanLoop.combineOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, hz, hn]

theorem prepare_count (input : m 210 = (h : ℤ)) :
    Counted prepareText m (7 + doubleTicks h) (fun n => n 202 = (terms h : ℤ)) := by
  let I (i : ℕ) (u : Memory) := u 26 = (i : ℤ) ∧ u 25 = 1 ∧ u 202 = (terms h : ℤ)
  have start : Counted (block setupOps) m 7 (I (h+1)) := by
    apply Counted.of_block setupOps rfl
    simp [I, setupOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, input, terms]
  apply start.seq
  intro u ready
  apply Counted.countdown (I := I) (k := 2) ready (fun _ _ state => state.1)
  · rintro i v ⟨remaining, one, saved⟩
    apply Counted.of_block doubleOps rfl
    simp [I, doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      show ctl = 256 from rfl, remaining, one, saved]
  · rintro v ⟨_, _, saved⟩
    simp [show ctl = 256 from rfl, Finsupp.update_apply, saved]

theorem exp_count (input : m 202 = (k : ℤ)) :
    Counted ExpLoop.text m (ExpLoop.ticks k) (fun _ => True) := by
  let I (i : ℕ) (u : Memory) := u 26 = (i : ℤ) ∧ u 25 = 1 ∧ u 202 - u 24 = (i : ℤ)
  have start : Counted (block ExpLoop.initOps) m 6 (I k) := by
    apply Counted.of_block ExpLoop.initOps rfl
    simp [I, ExpLoop.initOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, input]
  have sum : Counted ExpLoop.sumText m (6 + (k*(7+3)+3)) (fun _ => True) := by
    apply start.seq
    intro u ready
    apply Counted.countdown (I := I) (k := 7) ready (fun _ _ state => state.1)
    · rintro i v ⟨_, one, diff⟩
      apply Counted.of_block ExpLoop.stepOps rfl
      simp [I, ExpLoop.stepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        show ctl = 256 from rfl, one]
      omega
    · exact fun _ _ => trivial
  rw [show ExpLoop.ticks k = (6 + (k*(7+3)+3)) + 4 by unfold ExpLoop.ticks; omega]
  apply sum.seq
  exact fun _ _ => Counted.of_block ExpLoop.roundOps rfl trivial

theorem active_count (input : m 210 = (h : ℤ)) :
    Counted activeText m (activeTicks h) (fun _ => True) := by
  have start : Counted (block precisionOps) m 3
      (fun n => n 202 = (precision h : ℤ) ∧ n 210 = (h : ℤ)) := by
    apply Counted.of_block precisionOps rfl
    simp [precisionOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      input, precision, two_mul]
  apply start.seq
  rintro u ⟨index, saved⟩
  apply (pi_count index).seq
  intro v hv
  apply (prepare_count (hv.trans saved)).seq
  exact fun _ count => exp_count count

theorem below_count (a : Inputs m h x y) (lt : x < (h : ℤ)*y) :
    Counted text m (ticks h) (fun _ => True) := by
  have start : Counted (block testOps) m 2 (fun n => 0 < n 20 ∧ n 210 = (h : ℤ)) := by
    apply Counted.of_block testOps rfl
    simp [testOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      a.precision, a.numerator, a.denominator, lt]
  rw [ticks_eq]
  apply start.seq
  rintro u ⟨on, saved⟩
  exact Counted.positive (r := r[20]) on (active_count saved)

/-- Exact number of physical instructions up to the live return. -/
def steps (h : ℕ) (x y : ℤ) : ℕ := if (h : ℤ)*y ≤ x then 6 else ticks h

theorem steps_le (h : ℕ) (x y : ℤ) : steps h x y ≤ ticks h := by
  unfold steps ticks
  split <;> omega

/-- Exact count, with all the prefix, width and frame guarantees of `Runs`. -/
theorem exact_of_width {W : Window} (room : ctl < W.hi)
    (wide : width (w+h) ≤ (W.env 0).width) (a : Inputs m h x y)
    (hx : 0 ≤ x) (hy : 0 < y) (bx : bits x ≤ w) (by' : bits y ≤ w) :
    ExpLoop.Exact W text m (steps h x y) writes (Result h x y) := by
  rcases lt_or_ge x ((h : ℤ)*y) with lt | ge
  · rw [steps, ite_eq_right (not_le.mpr lt)]
    exact (below_count a lt).exact_of_runs (runs_of_width room wide a hx hy bx by')
  · rw [steps, ite_eq_left ge]
    obtain ⟨u, path, out, fr, pre⟩ := cutoff_exact room ((argWidth_le _).trans wide) a bx by' ge
    have frame := fr.mono cutoff_subset
    refine ⟨u, path, result_of_coin (a.frame frame) hx hy ?_ out.2
      (fun lt => False.elim (not_lt_of_ge ge lt)), frame, prefixIn_mono pre cutoff_subset⟩
    rw [Series.coin, ite_eq_left (show Int.ofNat h * y ≤ x from ge), Nat.cast_zero]
    exact out.1

end CVPRelease.GaussRAM
