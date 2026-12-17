import ExactCVP.ReleaseBudgetGateBounds
import ExactCVP.ReleaseBudgetGateControl

/-! A charged loop over the actual exponent. The counter is a value,
so there is no requirement that the rank fit in the address space. -/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

def scratch : Finset ℕ := rg 20 10 ∪ {256}
def firstWrites : Finset ℕ := scratch ∪ {210, 212}
def secondWrites : Finset ℕ := scratch ∪ {211}
def writes : Finset ℕ := firstWrites ∪ secondWrites

theorem scratch_ctl : ctl ∈ scratch := Finset.mem_union_right _ (Finset.mem_singleton_self 256)

theorem enlarge {w : Window} {t : Text} {m : Memory} {k : ℕ} {E F : Finset ℕ}
    {post : Memory → Prop} (h : Runs w t m k E post) (sub : E ⊆ F) : Runs w t m k F post :=
  h.mono sub le_rfl (fun _ _ v => v)

variable {w : Window} {n B e j : ℕ} {m : Memory}

structure PowState (e j : ℕ) (m : Memory) : Prop where
  le : j ≤ e
  one : m 20 = 1
  rem : m 21 = (j : ℤ)
  acc : m 22 = ((2^(e-j) : ℕ) : ℤ)

theorem double_run (r : Room w n B) (he : e ≤ n) (s : PowState e (j+1) m) :
    Runs w (block doubleOps) m 2 scratch (PowState e j) := by
  have hi := r.bank
  have le := s.le
  have wa : bits (m 22) ≤ (w.env 0).width := by
    rw [s.acc]
    exact r.pow (by omega)
  have wc : bits (m 21) ≤ (w.env 0).width := by
    rw [s.rem]
    exact r.rank.mono (by omega)
  have wo : bits (m 20) ≤ (w.env 0).width := by
    rw [s.one]
    exact r.small (x := 1) (by decide)
  apply Runs.block
  · simp [doubleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wa, wc, wo]
    omega
  · simp [doubleOps, writesIn, Named.Op.lower, Op.writeAddress, scratch]
  · refine ⟨by omega, ?_, ?_, ?_⟩
    · simp [doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, s.one]
    · simp [doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, s.rem, s.one]
    · have inc : e-j = e-(j+1)+1 := by omega
      simp [doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, s.acc,
        inc, pow_succ, mul_two]

/-- One test and two back-edge instructions per round, plus the final
failed test and exit transfer. This includes the zero-exponent path. -/
theorem power_run (r : Room w n B) (he : e ≤ n) (init : PowState e e m) :
    Runs w powerLoop m (e*5+3) scratch (fun u => u 22 = ((2^e : ℕ) : ℤ)) := by
  apply Runs.whilePos (I := PowState e) (n := e) (ticks := 2) r.bank scratch_ctl init
  · intro j s h
    change (0 < s 21 ↔ j ≠ 0) ∧ bits (s 21) ≤ _
    rw [h.rem]
    exact ⟨by omega, r.rank.mono (h.le.trans he)⟩
  · intro j s h
    apply (double_run r he h).result
    intro u _ hu
    refine ⟨hu.le, ?_, ?_, ?_⟩ <;>
      simp [show ctl = 256 from rfl, Finsupp.update_apply, hu.one, hu.rem, hu.acc]
  · intro s h
    simp [Finsupp.update_apply, show ctl = 256 from rfl, h.acc]

end CVPRelease.BudgetGate
