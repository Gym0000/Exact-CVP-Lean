import ExactCVP.ReleaseGaussRAMRuns

/-!
# Exact instruction counts from the control registers

The library `Runs` witnesses are upper bounds. To identify the actual
counts, track only the words that determine the jumps, on the same
lowered text. A placement with a halt immediately after the fragment
rules out any earlier live return. This leaves the width, time, value
and prefix proofs of the original `Runs` witness intact.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series
open RSA.Machine.Primitives

/-- An exact, live execution of the placed text with a partial observation
of the returned memory. The price bounds come separately from `Runs`. -/
def Counted (t : Text) (m : Memory) (k : ℕ) (post : Memory → Prop) : Prop :=
  ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered t) s.pc) →
    ∃ z, run P k s = PMF.pure z ∧ z.pc = s.pc + (lowered t).size ∧
      z.halted = false ∧ post z.mem

namespace Counted

variable {t b : Text} {m : Memory} {k j : ℕ} {Q R : Memory → Prop}

/-- If the bounded witness had returned earlier, the next instruction in
this particular placement would already have halted it. -/
theorem exact_of_runs {W : Window} {E : Finset ℕ}
    (count : Counted t m k Q) (bound : Runs W t m k E R) :
    ExpLoop.Exact W t m k E R := by
  obtain ⟨u, l, path, le, value, frame, pre⟩ := bound
  suffices l = k by subst l; exact ⟨u, path, value, frame, pre⟩
  by_contra ne
  let s : State := ⟨0, m, false, 0, 0⟩
  let f := fragment ctl (lowered t) 0
  let P := f ++ [.halt]
  have atZero : At P 0 f := (At.self P).left
  obtain ⟨z, _, pc, live, spans⟩ := path s rfl
  obtain ⟨v, full, _, running, _⟩ := count P s rfl rfl atZero
  have stop : P[z.pc]? = some .halt := by
    have endPC : z.pc = f.length := by simpa [s, f] using pc
    rw [endPC]
    simp [P]
  have split : k = l + (1 + (k-l-1)) := by omega
  have start := (spans P rfl atZero _ le_rfl).run
  rw [split, run_add, start, PMF.pure_bind, run_add, run_one, step_halt _ _ (live rfl) stop,
    PMF.pure_bind, run_halted _ _ _ rfl] at full
  have eq := ExpLoop.same_state full
  rw [← eq] at running
  contradiction

theorem seq (one : Counted t m k Q) (two : ∀ u, Q u → Counted b u j R) :
    Counted (.seq t b) m (k+j) R := by
  intro P s hm live code
  obtain ⟨v, start, pc, running, out⟩ := one P s hm live code.first
  obtain ⟨z, rest, finish, ok, res⟩ := two v.mem out P v rfl running (pc ▸ code.second)
  refine ⟨z, ?_, ?_, ok, res⟩
  · rw [run_add, start, PMF.pure_bind, rest]
  · rw [finish, pc, Nat.add_assoc]
    rfl

theorem of_block (ops : Ops) (clean : coinFree (lowered (block ops)) = true)
    (out : Q (evalBlock ops m)) : Counted (block ops) m ops.length Q := by
  induction ops generalizing m with
  | nil =>
    rintro P s rfl _live _code
    exact ⟨s, rfl, rfl, _live, out⟩
  | cons op ops ih =>
    change (coinFree (.atom (op.lower bank 0)) && coinFree (lowered (block ops))) = true at clean
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp clean
    have det : ∀ d, op.lower bank 0 ≠ .fairBit d := by
      intro d eq
      rw [eq] at first
      cases first
    let c := Deterministic.atom ctl (op.lower bank 0) det
    have head : Counted (.atom op) m 1 (fun u => u = (op.lower bank 0).eval m false) := by
      rintro P s rfl live code
      exact ⟨c.result s, c.correct P s live code, c.result_pc s, c.result_running s live, rfl⟩
    rw [List.length_cons, Nat.add_comm]
    apply head.seq
    rintro _ rfl
    exact ih rest out

theorem positive {r : Fin 256} (on : 0 < m r.val) (yes : Counted t m k Q) :
    Counted (.ifPos r t b) m (1+k) Q := by
  intro P s hm live code
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts code
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let u := testState r.val (s.pc+(lowered b).size+3) s
  have pc : u.pc = s.pc+(lowered b).size+3 := by simp [u, testState_pc, hm, on]
  obtain ⟨z, rest, finish, running, out⟩ := yes P u hm rfl (pc ▸ branch)
  refine ⟨z, ?_, ?_, running, out⟩
  · rw [run_add, test_run live head, PMF.pure_bind]
    exact rest
  · rw [finish, pc]
    change _ = s.pc + ((lowered t).size + (lowered b).size + 3)
    omega

/-- The invariant describes only the data on which the loop count
depends, and can ignore all intermediate arithmetic results. -/
theorem countdown {r : Fin 256} {I : ℕ → Memory → Prop}
    (start : I j m) (guard : ∀ i u, I i u → u r.val = (i : ℤ))
    (body : ∀ i u, I (i+1) u → Counted b u k (fun v => I i (v.update ctl 1)))
    (exit : ∀ u, I 0 u → Q (u.update ctl 1)) :
    Counted (.whilePos r b) m (j*(k+3)+3) Q := by
  induction j generalizing m with
  | zero =>
    intro P s hm live code
    obtain ⟨head, leave, _, _⟩ := At.whileParts code
    rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
    let u := testState r.val (s.pc+3) s
    let dest := s.pc+(lowered b).size+5
    have pc : u.pc = s.pc+1 := by simp [u, testState_pc, hm, guard 0 _ start]
    have edge : At P u.pc [.const ctl 1, .jmpPos ctl dest] := pc.symm ▸ leave
    refine ⟨transfer ctl dest u, ?_, ?_, rfl, exit s.mem (hm.symm ▸ start)⟩
    · rw [Nat.zero_mul, Nat.zero_add, show 3 = 1+2 by rfl, run_add, test_run live head,
        PMF.pure_bind]
      exact run_transfer P ctl dest u rfl edge
    · rw [transfer_pc]
      exact Nat.add_assoc ..
  | succ j ih =>
    intro P s hm live code
    obtain ⟨head, _, branch, edge⟩ := At.whileParts code
    rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
    let u := testState r.val (s.pc+3) s
    have pc : u.pc = s.pc+3 := by simp [u, testState_pc, hm, guard (j+1) _ start]
    obtain ⟨v, path, finish, running, out⟩ := body j m start P u hm rfl (pc ▸ branch)
    have backCode : At P v.pc [.const ctl 1, .jmpPos ctl s.pc] := by
      rw [finish, pc]
      exact edge
    let back := transfer ctl s.pc v
    have same : back.pc = s.pc := transfer_pc ..
    obtain ⟨z, tail, leave, ok, res⟩ := ih out P back rfl rfl (same ▸ code)
    refine ⟨z, ?_, by rw [leave, same], ok, res⟩
    have test : run P 1 s = PMF.pure u := test_run live head
    have jump : run P 2 v = PMF.pure back := run_transfer P _ _ _ running backCode
    rw [show (j+1)*(k+3)+3 = 1 + (k + (2 + (j*(k+3)+3))) by rw [Nat.succ_mul]; omega,
      run_add, test, PMF.pure_bind, run_add, path, PMF.pure_bind, run_add, jump, PMF.pure_bind, tail]

end Counted

end CVPRelease.GaussRAM
