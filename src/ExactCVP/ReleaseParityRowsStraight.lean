import ExactCVP.ReleaseParityRowsLayout

/-!
# Recovering exact ticks from the pilot's bounded block contracts

A straight-line fragment advances the program counter by one per tick.
Consequently a bounded return with budget equal to the fragment length
takes the entire budget. This lets the hash client reuse the existing
operand, memory and arithmetic proofs for the pilot's blocks.
-/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open LinftySVP.Algorithm (run_add)
open B.HashRAM (work in_work ctrl_work)

variable {W : Window} {m : Memory} {a b : Text} {k j n : ℕ} {E : Finset ℕ}
  {post : Memory → Prop}

/-- Every prefix of the indicated length is deterministic and falls through. -/
structure Straight (a : Text) (k : ℕ) : Prop where
  size : (lowered a).size = k
  step : ∀ (P : Program) (s : State), s.halted = false →
    At P s.pc (fragment ctl (lowered a) s.pc) →
    ∀ i ≤ k, ∃ z, run P i s = PMF.pure z ∧ z.pc = s.pc+i ∧ z.halted = false

theorem Straight.seq (f : Straight a k) (g : Straight b j) :
    Straight (.seq a b) (k+j) := by
  constructor
  · change (lowered a).size + (lowered b).size = _
    rw [f.size, g.size]
  intro P s live code i hi
  by_cases early : i ≤ k
  · exact f.step P s live code.first i early
  obtain ⟨y, path, pc, running⟩ := f.step P s live code.first k le_rfl
  have ptr : y.pc = s.pc+(lowered a).size := by rw [pc, f.size]
  obtain ⟨z, next, fin, ok⟩ := g.step P y running (ptr ▸ code.second) (i-k) (by omega)
  refine ⟨z, ?_, by omega, ok⟩
  rw [show i = k+(i-k) by omega, run_add, path, PMF.pure_bind]
  exact next

theorem straight_block (os : Ops) (det : ∀ o ∈ os, ∀ d, o.lower bank 0 ≠ .fairBit d) :
    Straight (block os) os.length := by
  induction os with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro P s live _ i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨s, rfl, rfl, live⟩
  | cons o os ih =>
    have head : Straight (.atom o) 1 := by
      refine ⟨rfl, ?_⟩
      intro P s live code i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · exact ⟨s, rfl, rfl, live⟩
      · let c := LinftySVP.Algorithm.Structured.Deterministic.atom ctl (o.lower bank 0)
          (det o List.mem_cons_self)
        exact ⟨c.result s, c.correct P s live code, rfl, rfl⟩
    rw [List.length_cons, Nat.add_comm]
    exact head.seq (ih (fun x hx => det x (List.mem_cons_of_mem _ hx)))

theorem Straight.exact_run (f : Straight a k) (path : Runs W a m k E post) :
    ∃ z, ExactRun W a m z k E ∧ post z := by
  obtain ⟨z, i, steps, bound, result, frame, pre⟩ := path
  let s : State := ⟨0, m, false, 0, 0⟩
  let P := fragment ctl (lowered a) 0
  have code : At P s.pc (fragment ctl (lowered a) s.pc) :=
    LinftySVP.Algorithm.Structured.At.self P
  obtain ⟨v, _, pc, _, spans⟩ := steps s rfl
  have ret := (spans P rfl code _ le_rfl).run
  obtain ⟨y, runY, next, _⟩ := f.step P s rfl code i bound
  have eq : v = y := by
    have hv : v ∈ (run P i s).support := by rw [ret]; simp
    rw [runY] at hv
    exact (PMF.mem_support_pure_iff _ _).mp hv
  rw [eq, next, f.size] at pc
  obtain rfl := Nat.add_left_cancel pc
  exact ⟨z, ⟨steps, frame, pre⟩, result⟩

/-- A forward index and backward guard, with the frame at loop entry
available for reading every invariant input. -/
theorem forward_exact {r : Fin 256} {I : ℕ → Memory → Prop}
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (bound : n ≤ W.hi)
    (init : I 0 m)
    (counter : ∀ i s, I i s → s r.val = ((n-i : ℕ) : ℤ))
    (stable : ∀ i s, I i s → I i (s.update ctl 1))
    (round : ∀ i : Fin n, ∀ s, SameOutside E m s → I i.val s →
      ∃ z, ExactRun W b s z k E ∧ I (i.val+1) z) :
    ∃ z, ExactRun W (.whilePos r b) m z (n*(k+3)+3) E ∧ I n z := by
  let J := fun j s => j ≤ n ∧ SameOutside E m s ∧ I (n-j) s
  have start : J n m := ⟨le_rfl, SameOutside.refl _ _, by simpa using init⟩
  have reg : ∀ j s, J j s → s r.val = (j : ℤ) := by
    rintro j s ⟨hj, _, inv⟩
    rw [counter _ _ inv, Nat.sub_sub_self hj]
  have keep : ∀ j s, J j s → J j (s.update ctl 1) := by
    rintro j s ⟨hj, fr, inv⟩
    exact ⟨hj, fr.update ctrl 1, stable _ _ inv⟩
  have step : ∀ j s, j < n → J (j+1) s → ∃ z, ExactRun W b s z k E ∧ J j z := by
    rintro j s hj ⟨_, fr, inv⟩
    obtain ⟨z, path, next⟩ := round ⟨n-(j+1), by omega⟩ s fr inv
    refine ⟨z, path, hj.le, fr.trans path.frame, ?_⟩
    change I (n-(j+1)+1) z at next
    rwa [show n-(j+1)+1 = n-j by omega] at next
  obtain ⟨z, path, last, _⟩ := ExactRun.countdown room ctrl bound reg keep step start
  exact ⟨z, path, last.2.2⟩

#print axioms straight_block
#print axioms Straight.exact_run
#print axioms forward_exact

end CVPRelease.ParityRows
