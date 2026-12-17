import ExactCVP.ReleaseOrientTestRun

/-!
# Physical return to a caller and logarithmic instruction costs

The count and final memory are independent of the placement. Both the
instruction charges and the frame below concern the actual run, including
the compiler's transfers. No array address contributes to the time bound.
-/

namespace CVPRelease.OrientTest

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)

/-- Polynomial in rank, data bits and *entry* PC bits. Nine further bits
cover both the bank and all jump targets relative to this entry. -/
def bitTime (n B P : ℕ) : ℕ :=
  (1 + 3 * (P + 9) + (n + B + P + 22)^2) * (5 * n + 17)

theorem address_bound (pc : ℕ) :
    addressBits (max 257 (pc + 22)) ≤ addressBits pc + 9 := by
  have h : pc < 2 ^ addressBits pc := Nat.size_le.mp le_rfl
  apply Nat.size_le.mpr
  rw [pow_add]
  change max 257 (pc + 22) < 2 ^ addressBits pc * 512
  omega

variable {c : Schedule} {n u v k : ℕ} {m : Memory} {P : Program} {s z : State}

/-- Applying the actual span's price inequality to the returned state.
The data term is independent of the size of any pre-existing scratch words. -/
theorem span_time (span : Span (window c n u v) z.pc P s z k)
    (pc : z.pc = s.pc + 22) (le : k ≤ ticks c n) :
    z.time ≤ s.time + bitTime n (dataWidth c u v) (addressBits s.pc) := by
  apply span.time.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul _ (le.trans (ticks_le c n))
  have addr := address_bound s.pc
  rw [pc]
  simp only [Window.unit, Window.env, price, window, BudgetGate.localWindow]
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

/-- A single execution at an arbitrary placement. The span contains both
the deterministic RAM run and its operand and address bounds. -/
structure Returned (c : Schedule) (n u v : ℕ) (P : Program) (s z : State) (k : ℕ) : Prop where
  output : Output c n u v s.mem z.mem
  steps : Steps (window c n u v) program s.mem z.mem k
  count : k ≤ ticks c n
  prefixIn : PrefixIn program s.mem k writes
  pc : z.pc = s.pc + 22
  live : z.halted = false
  span : Span (window c n u v) z.pc P s z k
  written : WritePrefix P s k writes
  access : BudgetGate.AccessBelow P s k 257
  time : z.time ≤ s.time + bitTime n (dataWidth c u v) (addressBits s.pc)

theorem Returned.run (ret : Returned c n u v P s z k) :
    LinftySVP.Algorithm.run P k s = PMF.pure z := ret.span.run

theorem Returned.runs (ret : Returned c n u v P s z k) :
    Runs (window c n u v) program s.mem (ticks c n) writes (Output c n u v s.mem) :=
  ⟨z.mem, k, ret.steps, ret.count, ret.output, ret.output.frame, ret.prefixIn⟩

/-- The frame holds during the call, even before a final bit has been set. -/
theorem Returned.frame_at (ret : Returned c n u v P s z k) {j : ℕ} (before : j ≤ k)
    {x : State} (hx : x ∈ (LinftySVP.Algorithm.run P j s).support) : SameOutside writes s.mem x.mem :=
  ret.written.frame j before x hx

/-- No array word is even addressed, including by an indirect instruction. -/
theorem Returned.no_access (ret : Returned c n u v P s z k) (a : ℕ) (high : 256 < a) :
    AtSteps P k s (fun mem op => a ∉ memoryAddresses mem op) :=
  ret.access.excludes high

/-- The same instruction count and return memory work for every caller
program, entry PC, incoming time and incoming space counter. -/
theorem program_correct (i : AtInput c n u v m) :
    ∃ (y : Memory) (j : ℕ),
      Steps (window c n u v) program m y j ∧ j ≤ ticks c n ∧
      Output c n u v m y ∧ SameOutside writes m y ∧ PrefixIn program m j writes ∧
      ∀ (Q : Program) (x : State), x.mem = m → x.halted = false →
        At Q x.pc (fragment ctl (lowered program) x.pc) →
        ∃ t : State, t.mem = y ∧ Returned c n u v Q x t j := by
  obtain ⟨y, j, path, le, out, fr, pre⟩ := run_any_size i
  refine ⟨y, j, path, le, out, fr, pre, ?_⟩
  intro Q x hm live placed
  obtain ⟨t, mem, pc, running, pay⟩ := path x hm
  have paid := pay Q live placed t.pc pc.ge
  rw [program_size] at pc
  refine ⟨t, mem, ?_, ?_, le, ?_, pc, running live, paid, pre Q x hm live placed,
    BudgetGate.span_access paid, span_time paid pc le⟩
  · rw [hm, mem]
    exact out
  · rw [hm, mem]
    exact path
  · rw [hm]
    exact pre

/-- Direct placed version of the call contract. -/
theorem program_placed (i : AtInput c n u v s.mem) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered program) s.pc)) :
    ∃ (j : ℕ) (t : State), Returned c n u v P s t j := by
  obtain ⟨_, j, _, _, _, _, _, place⟩ := program_correct i
  obtain ⟨t, _, ret⟩ := place P s rfl live placed
  exact ⟨j, t, ret⟩

#print axioms bitTime
#print axioms address_bound
#print axioms span_time
#print axioms Returned.run
#print axioms Returned.runs
#print axioms Returned.frame_at
#print axioms Returned.no_access
#print axioms program_correct
#print axioms program_placed

end CVPRelease.OrientTest
