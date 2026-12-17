import ExactCVP.ReleaseTrimRAMLayout

/-! The empty path never reads a score. The exponent is a value, with
no address bound on the number of doublings. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

open RSA.Machine.Primitives
variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}

theorem branch_on {r : Fin 256} {a b : Text} {E : Finset ℕ}
    (on : 0 < s r.val) (room : ctl < W.hi) (wide : bits (s r.val) ≤ (W.env 0).width)
    (h : ExactRun W a s y k E) : ExactRun W (.ifPos r a b) s y (1+k) E := by
  have t := Build.Trace.ifPos (r := r) (b := b) on room wide
    (show Build.Trace W E a s y k from ⟨h.steps, h.frame, h.writes⟩)
  exact ⟨t.steps, t.frame, t.writes⟩

theorem branch_off {r : Fin 256} {a b : Text} {E : Finset ℕ}
    (off : ¬ 0 < s r.val) (room : ctl < W.hi) (wide : bits (s r.val) ≤ (W.env 0).width)
    (ctrl : ctl ∈ E) (h : ExactRun W b s y k E) :
    ExactRun W (.ifPos r a b) s (y.update ctl 1) (1+k+2) E := by
  have t := Build.Trace.ifNonpos (r := r) (a := a) off room wide ctrl
    (show Build.Trace W E b s y k from ⟨h.steps, h.frame, h.writes⟩)
  exact ⟨t.steps, t.frame, t.writes⟩

theorem skip_exact (W : Window) (s : Memory) (E : Finset ℕ) : ExactRun W .skip s s 0 E :=
  ⟨Steps.skip W s, SameOutside.refl _ _, (Build.Trace.skip W E s).writes⟩

theorem zero_exact {r : Fin 256} {E : Finset ℕ} (room : 256 < W.hi) (dst : r.val ∈ E) :
    ExactRun W (block [.const r 0]) s (s.update r.val 0) 1 E := by
  have hi := r.isLt.trans room
  have safe : safeBlock W [.const r 0] s := by
    have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
    simp [safeBlock, safeOp, lower, Op.instruction, operands, memoryAddresses, hi, zero]
  have writes : writesIn E [.const r 0] s := by
    simp [writesIn, lower, Op.writeAddress, dst]
  simpa [evalBlock, lower, Op.eval] using ExactRun.ofBlock _ safe writes

theorem minimum_exact (l : Layout W c u w) (h : Input c f s) (fit : Bounds c f w) :
    ∃ y, ExactRun W minimumText s y (minTicks u) ScoreRAM.minWrites ∧ y 220 = minimum f := by
  have width : bits (s 215) ≤ (W.env 0).width := h.resident.count ▸ address_word l.count
  have count := h.resident.count
  by_cases pos : 0 < u
  · obtain ⟨y, path, tr, _⟩ := ScoreRAM.min_exact pos l.scoreHigh l.scoreEnd h.resident
      fit.scores (by have := l.words; omega)
    obtain ⟨i, best, _, eq⟩ := tr.winner
    rw [minTicks, ite_eq_left pos]
    have on : 0 < s 215 := by omega
    refine ⟨y, branch_on (r := r[215]) on l.room width path, ?_⟩
    rw [eq, minimum_eq i (fun j => best.minimal j j.isLt)]
  · rw [minTicks, ite_eq_right pos]
    have off : ¬0 < s 215 := by omega
    refine ⟨_, branch_off (r := r[215]) off l.room width (by decide)
      (zero_exact (r := r[220]) l.room (by decide)), ?_⟩
    simp [show ctl = 256 from rfl, Finsupp.update_apply, minimum, pos]

open BudgetGate (PowState)

theorem power_init_exact (l : Layout W c u w) (h : Input c f s) :
    ∃ y, ExactRun W (block powerInit) s y 5 BudgetGate.scratch ∧ PowState c.exp c.exp y := by
  have room := l.room
  have wa : addressBits c.a ≤ (W.env 0).width := l.budget.rank.mono (Nat.le_add_right ..)
  have wd : addressBits c.d ≤ (W.env 0).width := l.budget.rank.mono (by unfold Params.exp; omega)
  have wp : bits (18*(c.d : ℤ)) ≤ (W.env 0).width := by
    have hp : 18 * (c.d : ℤ) = ((18*c.d : ℕ) : ℤ) := by simp
    rw [hp]
    exact l.budget.rank.mono (Nat.le_add_left ..)
  have eighteen : bits (18 : ℤ) ≤ (W.env 0).width := l.budget.small (x := 18) (by decide)
  have safe : safeBlock W powerInit s := by
    simp [powerInit, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.a, h.d, l.one, eighteen, wa, wd, wp]
    omega
  have writes : writesIn BudgetGate.scratch powerInit s := by
    simp [powerInit, writesIn, lower, Op.writeAddress, BudgetGate.scratch]
  refine ⟨_, ExactRun.ofBlock _ safe writes, le_rfl, ?_, ?_, ?_⟩ <;>
    simp [powerInit, evalBlock, lower, Op.eval, Finsupp.update_apply,
      h.a, h.d, Params.exp, add_comm]

theorem double_exact (l : Layout W c u w) (h : PowState c.exp (k+1) s) :
    ∃ y, ExactRun W (block BudgetGate.doubleOps) s y 2 BudgetGate.scratch ∧
      PowState c.exp k y := by
  have room := l.room
  have le := h.le
  have wa : bits (s 22) ≤ (W.env 0).width := by rw [h.acc]; exact l.budget.pow (by omega)
  have wc : bits (s 21) ≤ (W.env 0).width := by rw [h.rem]; exact l.budget.rank.mono le
  have wo : bits (s 20) ≤ (W.env 0).width := by rw [h.one]; exact l.one
  have safe : safeBlock W BudgetGate.doubleOps s := by
    simp [BudgetGate.doubleOps, safeBlock, safeOp, lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wa, wc, wo]
    omega
  have writes : writesIn BudgetGate.scratch BudgetGate.doubleOps s := by
    simp [BudgetGate.doubleOps, writesIn, lower, Op.writeAddress, BudgetGate.scratch]
  have inc : c.exp-k = c.exp-(k+1)+1 := by omega
  refine ⟨_, ExactRun.ofBlock _ safe writes, by omega, ?_, ?_, ?_⟩ <;>
    simp [BudgetGate.doubleOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
      h.one, h.rem, h.acc, inc, pow_succ, mul_two]

theorem power_loop_exact (l : Layout W c u w) (h : PowState c.exp k s) :
    ∃ y, ExactRun W BudgetGate.powerLoop s y (k*5+3) BudgetGate.scratch ∧
      y 20 = 1 ∧ y 22 = ((2^c.exp : ℕ) : ℤ) := by
  induction k generalizing s with
  | zero =>
    have off : ¬0 < s 21 := by simp [h.rem]
    have wide : bits (s 21) ≤ (W.env 0).width := by rw [h.rem]; exact Nat.zero_le _
    refine ⟨_, ⟨Steps.whileDone off l.room wide,
      (SameOutside.refl _ _).update BudgetGate.scratch_ctl 1,
      prefixIn_whileDone off BudgetGate.scratch_ctl⟩, ?_, ?_⟩ <;>
      simp [Finsupp.update_apply, show ctl = 256 from rfl, h.one, h.acc]
  | succ k ih =>
    have on : 0 < s 21 := by simp [h.rem]
    have wide : bits (s 21) ≤ (W.env 0).width := by rw [h.rem]; exact l.budget.rank.mono h.le
    obtain ⟨y, first, step⟩ := double_exact l h
    have updated : PowState c.exp k (y.update ctl 1) := by
      refine ⟨step.le, ?_, ?_, ?_⟩ <;>
        simp [Finsupp.update_apply, show ctl = 256 from rfl, step.one, step.rem, step.acc]
    obtain ⟨z, tail, result⟩ := ih updated
    rw [show (k+1)*5+3 = 1+2+2+(k*5+3) by omega]
    exact ⟨z, ⟨Steps.whileMore on l.room wide first.steps tail.steps,
      (first.frame.update BudgetGate.scratch_ctl 1).trans tail.frame,
      prefixIn_whileMore on BudgetGate.scratch_ctl first.steps first.writes tail.writes⟩, result⟩

structure Ready (c : Params) (f : Fin u → ℤ) (s : Memory) : Prop where
  input : Input c f s
  low : s 220 = minimum f
  one : s 20 = 1
  cap : s 22 = ((2^c.exp : ℕ) : ℤ)

theorem prepare_exact (l : Layout W c u w) (h : Input c f s) (fit : Bounds c f w) :
    ∃ m y, ExactRun W minimumText s m (minTicks u) (indexWrites c u) ∧
      ExactRun W powerText m y (powerTicks c) (indexWrites c u) ∧ Ready c f y := by
  obtain ⟨m, path, val⟩ := minimum_exact l h fit
  have sub : ScoreRAM.minWrites ⊆ indexWrites c u := by
    intro i hi
    rw [ScoreRAM.mem_minWrites] at hi
    rw [mem_indexWrites]
    omega
  have mid := h.keep l (path.frame.mono sub)
  obtain ⟨v, init, start⟩ := power_init_exact l mid
  obtain ⟨y, loop, one, cap⟩ := power_loop_exact l start
  have power := init.seq loop
  have free : BudgetGate.scratch ⊆ indexWrites c u :=
    Finset.Subset.trans (by decide : BudgetGate.scratch ⊆ regs) Finset.subset_union_left
  exact ⟨m, y, path.enlarge sub, power.enlarge free, mid.keep l (power.frame.mono free),
    (power.frame 220 (by decide)).trans val, one, cap⟩

#print axioms prepare_exact
end CVPRelease.TrimRAM
