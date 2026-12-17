import ExactCVP.ReleaseOrientTestAccess

/-! Exact instruction counts. A live return in every caller determines
its own length, since a caller can end at the fragment boundary. -/

namespace CVPRelease.OrientTest

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open BudgetGate (Room PowState powerLoop nonposBit)

variable {w : Window} {code : Text} {m y z : Memory} {j k n e B : ℕ}

private theorem length_le (a : Steps w code m y j) (b : Steps w code m z k) : j ≤ k := by
  let s : State := ⟨0, m, false, 0, 0⟩
  let P := fragment ctl (lowered code) 0
  obtain ⟨x, _, _, live, runA⟩ := a s rfl
  obtain ⟨t, _, pc, _, runB⟩ := b s rfl
  have p := (runA P rfl (At.self P) _ le_rfl).run
  have q := (runB P rfl (At.self P) _ le_rfl).run
  by_contra! lt
  have seen : t ∈ (run P k s).support := by rw [q, PMF.mem_support_pure_iff]
  apply (fetch_live p (live rfl) lt seen).1
  apply List.getElem?_eq_none
  simp [P, pc, s]

theorem length_unique (a : Steps w code m y j) (b : Steps w code m z k) : j = k :=
  le_antisymm (length_le a b) (length_le b a)

private def arithmetic : Instr → Bool
  | .const .. | .add .. | .sub .. | .mul .. | .ediv .. => true
  | _ => false

private theorem straight_length (path : Steps w code m y k)
    (ops : (fragment ctl (lowered code) 0).all arithmetic = true) :
    k = (lowered code).size := by
  let s : State := ⟨0, m, false, 0, 0⟩
  let P := fragment ctl (lowered code) 0
  have put : At P s.pc (fragment ctl (lowered code) s.pc) := At.self P
  obtain ⟨t, _, pc, live, paid⟩ := path s rfl
  have done := (paid P rfl put _ le_rfl).run
  have advance (l : ℕ) (hl : l ≤ k) :
      ∃ u : State, run P l s = PMF.pure u ∧ u.pc = l ∧ u.halted = false := by
    induction l with
    | zero => exact ⟨s, rfl, rfl, rfl⟩
    | succ l ih =>
      obtain ⟨u, hu, hpc, on⟩ := ih (by omega)
      have seen : u ∈ (run P l s).support := by rw [hu, PMF.mem_support_pure_iff]
      have fetch := (fetch_live done (live rfl) hl seen).1
      obtain ⟨op, get⟩ := Option.ne_none_iff_exists'.mp fetch
      have ok := List.all_eq_true.mp ops op (fetch_in_fragment path rfl rfl put l hl u seen on op get)
      have det := step_deterministic P u op on get (by intro h; subst op; cases ok)
        (by intro d h; subst op; cases ok)
      refine ⟨deterministicState u op, ?_, ?_, rfl⟩
      · rw [run_add, hu, PMF.pure_bind, run_one, det]
      · rw [← hpc]
        cases op <;> first | rfl | cases ok
  obtain ⟨u, hu, hpc, _⟩ := advance k le_rfl
  have eq : u = t := (PMF.mem_support_pure_iff _ _).mp (by
    rw [← done, hu, PMF.mem_support_pure_iff])
  rw [eq, pc] at hpc
  simpa [s] using hpc.symm

/-- Exactly five steps per round of the existing budget-gate loop. -/
theorem power_exact (room : Room w n B) (bound : e ≤ n) (state : PowState e j m) :
    ∃ y, Steps w powerLoop m y (j * 5 + 3) ∧ y 22 = ((2^e : ℕ) : ℤ) ∧
      SameOutside BudgetGate.scratch m y := by
  have wide : bits (m 21) ≤ (w.env 0).width := by
    rw [state.rem]
    exact room.rank.mono (state.le.trans bound)
  induction j generalizing m with
  | zero =>
    have off : ¬ 0 < m 21 := by rw [state.rem]; simp
    refine ⟨_, Steps.whileDone (r := r[21]) off room.bank wide, ?_,
      (SameOutside.refl _ m).update BudgetGate.scratch_ctl 1⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, state.acc]
  | succ j ih =>
    have on : 0 < m 21 := by rw [state.rem]; omega
    obtain ⟨u, l, body, _, next, fr, _⟩ := BudgetGate.double_run room bound state
    have len : l = 2 := straight_length body rfl
    subst l
    have step : PowState e j (u.update ctl 1) := by
      refine ⟨next.le, ?_, ?_, ?_⟩ <;>
        simp [Finsupp.update_apply, show ctl = 256 from rfl, next.one, next.rem, next.acc]
    obtain ⟨v, tail, val, rest⟩ := ih step (by
      rw [step.rem]
      exact room.rank.mono (step.le.trans bound))
    rw [show (j+1)*5+3 = 1+2+2+(j*5+3) by omega]
    exact ⟨v, Steps.whileMore (r := r[21]) on room.bank wide body tail, val,
      (fr.update BudgetGate.scratch_ctl 1).trans rest⟩

/-- The final positive test takes two steps on dense input and four on sparse. -/
private theorem branch_exact (room : Room w n B) {a b : ℕ}
    (diff : m 27 = (a : ℤ) - b) (wide : bits (m 27) ≤ (w.env 0).width) :
    ∃ y, Steps w (nonposBit r[210]) m y (if a ≤ b then 4 else 2) := by
  have hi := room.bank
  by_cases le : a ≤ b
  · rw [ite_eq_left le]
    have no : ¬ 0 < m 27 := by omega
    refine ⟨_, Steps.ifFalse (r := r[27]) no room.bank wide
      (Steps.atom (.const r[210] 1) (by simp [Named.Op.lower]) ?_)⟩
    have one : bits (1:ℤ) ≤ (w.env 0).width := room.small (x := 1) (by decide)
    simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, one]
    omega
  · rw [ite_eq_right le]
    have yes : 0 < m 27 := by omega
    refine ⟨_, Steps.ifTrue (r := r[27]) yes room.bank wide
      (Steps.atom (.const r[210] 0) (by simp [Named.Op.lower]) ?_)⟩
    have zero : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
    simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, zero]
    omega

variable {c : Schedule} {u v : ℕ}

/-- Branch-sensitive count of executed instructions, including all transfers. -/
def exactTicks (c : Schedule) (n u v : ℕ) :=
  5 * exponent c n + (if u * v ≤ threshold c n then 17 else 15)

theorem exact_length (room : Room w n (dataWidth c u v)) (i : AtInput c n u v m)
    (path : Steps w program m y k) : k = exactTicks c n u v := by
  obtain ⟨a, la, init, _, start, fa, _⟩ := init_run room i
  have lena : la = 4 := straight_length init rfl
  obtain ⟨b, loop, pow, fb⟩ := power_exact room (exponent_le c n) start
  have entry := i.frame ((fa.trans fb).mono (show BudgetGate.scratch ⊆ writes from
    Finset.subset_union_left))
  obtain ⟨x, lx, test, _, val, _, _⟩ := compare_run room entry pow
  have lenx : lx = 6 := straight_length test rfl
  obtain ⟨t, branch⟩ := branch_exact room val.2.2 (by
    rw [val.2.2]
    exact (room.data (width_product c u v)).diff (power_word room))
  have len := length_unique path (init.seq (loop.seq (test.seq branch)))
  unfold exactTicks
  split <;> split_ifs at len <;> omega

/-- An exact path for a caller-supplied window. The count is fixed by the
rank, denominator and original lengths, before any caller is chosen. -/
theorem program_exact (room : Room w n (dataWidth c u v)) (i : AtInput c n u v m) :
    ∃ t : Memory, Steps w program m t (exactTicks c n u v) ∧ Output c n u v m t ∧
      SameOutside writeCells m t ∧ PrefixIn program m (exactTicks c n u v) writeCells := by
  obtain ⟨t, l, path, _, out, fr, pre⟩ := tight_run room i
  obtain rfl := exact_length room i path
  exact ⟨t, path, out, fr, pre⟩

/-- The tight Compose.Runs interface requires only the five-word input. -/
theorem exact_run (i : AtInput c n u v m) :
    Runs (window c n u v) program m (exactTicks c n u v) writeCells (Output c n u v m) := by
  obtain ⟨t, path, out, fr, pre⟩ := program_exact
    (w := window c n u v) ⟨Nat.lt_succ_self 256, le_rfl⟩ i
  exact ⟨t, _, path, le_rfl, out, fr, pre⟩

theorem exact_placed {P : Program} {s : State} (i : AtInput c n u v s.mem)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered program) s.pc)) :
    ∃ t : State, Returned c n u v P s t (exactTicks c n u v) ∧
      Footprint P s t (exactTicks c n u v) ∧ run P (exactTicks c n u v) s = PMF.pure t := by
  obtain ⟨l, t, ret⟩ := program_placed i live placed
  have eq := exact_length ⟨Nat.lt_succ_self 256, le_rfl⟩ i ret.steps
  subst l
  exact ⟨t, ret, ret.footprint live placed, ret.run⟩

#print axioms length_unique
#print axioms power_exact
#print axioms exact_length
#print axioms program_exact
#print axioms exact_run
#print axioms exact_placed

end CVPRelease.OrientTest
