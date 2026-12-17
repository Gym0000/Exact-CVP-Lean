import ExactCVP.ReleaseScalarLoopBody

/-!
# The bounded loop, including the actual stopping time

An active head has exactly as many slots left as its guard says. The
induction counts consumed slots separately from machine clocks. The
successful back edge leads directly to the failed guard.
-/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open ExpLoop (Exact)

variable {W : Window} {m u : Memory} {q c : ℚ} {w p src d l j : ℕ}
  {x : Scalar.Tape (tapeSize q c p)} {a : Option ℤ}

structure Final (src : ℕ) (x : Scalar.Tape (tapeSize q c p))
    (d : ℕ) (a : Option ℤ) (m : Memory) : Prop where
  position : Position src x d 0 a m
  last : Last x d a m
  control : m 256 = 1

theorem exit_exact (b : Bounds W q c w p src) (pos : Position src x d l a m)
    (last : Last x d a m) (zero : m 245 = 0) :
    Exact W loopText m 3 loopWrites (Final src x d a) := by
  have off : ¬ 0 < m (245 : Fin 256).val := by change ¬ 0 < m 245; omega
  have wd : bits (m (245 : Fin 256).val) ≤ (W.env 0).width := by
    change bits (m 245) ≤ _
    rw [zero]
    exact Nat.zero_le _
  have atExit : Position src x d 0 a m :=
    ⟨pos.resident, pos.regs.status, pos.regs.scalar, by simp [zero], pos.regs.counter⟩
  refine ⟨_, Steps.whileDone off b.room wd, ⟨atExit.control b.high, last.control, ?_⟩,
    (SameOutside.refl _ m).update control_mem 1, prefixIn_whileDone off control_mem⟩
  change (m.update 256 1) 256 = 1
  simp

private theorem prepend_round {k : ℕ} {post : Memory → Prop}
    (b : Bounds W q c w p src) (guard : m 245 = ((l+1 : ℕ) : ℤ))
    (left : l+1 ≤ attempts p) (one : Steps W body m u k)
    (frame : SameOutside loopWrites m u) (wr : PrefixIn body m k loopWrites)
    (rest : Exact W loopText (u.update ctl 1) j loopWrites post) :
    Exact W loopText m (1+k+2+j) loopWrites post := by
  have on : 0 < m (245 : Fin 256).val := by change 0 < m 245; omega
  have wd : bits (m (245 : Fin 256).val) ≤ (W.env 0).width := by
    change bits (m 245) ≤ _
    rw [guard]
    exact b.counter left
  obtain ⟨v, tail, value, endFrame, endWr⟩ := rest
  exact ⟨v, Steps.whileMore on b.room wd one tail, value,
    (frame.update control_mem 1).trans endFrame,
    prefixIn_whileMore on control_mem one wr endWr⟩

/-- Resume an arbitrary prefix of rejected slots. The equality for the
clock charges every previous and future physical attempt exactly once. -/
theorem suffix_exact (b : Bounds W q c w p src) (total : d + l = attempts p)
    (pos : Position src x d l none m) (rejected : Rejected x d)
    (previous : 0 < d → Last x d none m) :
    ∃ used a n, Stop x used a ∧
      Scalar.scanFrom (slot x) (ScalarBounds.nearest c) l d total.le =
        (used, a.getD (ScalarBounds.nearest c)) ∧
      elapsed x d + n = elapsed x used + 3 ∧
      Exact W loopText m n loopWrites (Final src x used a) := by
  induction l generalizing d m with
  | zero =>
    rw [Nat.add_zero] at total
    subst d
    refine ⟨attempts p, none, 3, .exhausted (fun i => rejected i i.isLt), rfl, rfl, ?_⟩
    exact exit_exact b pos (previous (ScalarBounds.attempts_pos _)) pos.regs.guard
  | succ l ih =>
    have hd : d < attempts p := by omega
    let i : Fin (attempts p) := ⟨d, hd⟩
    obtain ⟨u, one, ⟨next, last⟩, fr, wr⟩ := body_exact b i total pos
    have back : Position src x (d+1) l (slot x ⟨d, hd⟩) (u.update ctl 1) :=
      next.control b.high
    have seen : Last x (d+1) (slot x ⟨d, hd⟩) (u.update ctl 1) := last.control
    have guard : m 245 = ((l+1 : ℕ) : ℤ) := pos.regs.guard
    have step := elapsed_succ x hd
    rw [Scalar.scanFrom]
    cases answer : slot x ⟨d, hd⟩ with
    | none =>
      rw [answer] at back seen
      obtain ⟨used, a, n, stop, scan, cost, tail⟩ :=
        ih (by omega) back (rejected.succ answer) (fun _ => seen)
      refine ⟨used, a, 1 + bodySteps x i + 2 + n, stop, scan, ?_,
        prepend_round b guard (by omega) one fr wr tail⟩
      unfold i
      omega
    | some k =>
      rw [answer] at back seen
      have tail := exit_exact b back seen back.regs.guard
      refine ⟨d+1, some k, 1 + bodySteps x i + 2 + 3, .hit i k rejected answer,
        rfl, ?_, prepend_round b guard (by omega) one fr wr tail⟩
      unfold i
      omega

/-- At loop entry the logical and physical counters start at zero.
At exit they agree on both the number of attempts and the scalar. -/
theorem loop_exact (b : Bounds W q c w p src)
    (pos : Position src x 0 (attempts p) none m) :
    ∃ used a, Stop x used a ∧
      (IntegerSampler.plan q c (1 / 2 ^ p)).run (Scalar.reindex (tape_eq b.positive c p) x) =
        (used, a.getD (ScalarBounds.nearest c)) ∧
      Exact W loopText m (elapsed x used + 3) loopWrites (Final src x used a) := by
  obtain ⟨used, a, n, stop, scan, cost, path⟩ :=
    suffix_exact b (Nat.zero_add _) pos (fun _ h => (Nat.not_lt_zero _ h).elim)
      (fun h => (Nat.lt_irrefl _ h).elim)
  rw [elapsed_zero, Nat.zero_add] at cost
  rw [cost] at path
  exact ⟨used, a, stop, (plan_scan b.positive x).trans scan, path⟩

end CVPRelease.ScalarLoop
