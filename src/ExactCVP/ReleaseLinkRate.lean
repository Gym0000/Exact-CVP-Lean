import ExactCVP.ReleaseLink
import ExactCVP.ReleaseClear
import CVP.UniformRate
import Mathlib
import ExactCVP.ReleaseLinkRateReturn

/-!
# Uniform rates for compiled guest calls

* `addressBits_linear` and `addressBits_rate` handle all ranks and lengths.
* `allowance_rate`, `allowance_budget_rate` and `totalFee_sum_rate` charge the
  original costs, including the physical PC and repeated journal entries.
* `clear_return` and `finish_contract` apply directly to an invocation.
  `clear_after` allows a separately paid output extraction.
* `uniform_call` starts with a prepared image. `uniform_program` also runs
  the copy loop. Both return to an arbitrary continuation.
* `run_at_end` specializes to fall-through, giving a single actual host
  distribution at a common observation bound for all paths.

A guest result in a coupling is a mathematical observation of the live
return. The code below does not claim to store that result after erasure.
-/

namespace CVPRelease.LinkRate

open CVP.Parameters LinftySVP.Algorithm Guest Simulation CVPRelease.Flow

/-- Concrete initial conditions for the optional copy loop. The scratch
words and previous physical counters are unrestricted. -/
theorem copy_start {B src : ℕ} {m : Memory} {x : List Bool}
    (high : 257 ≤ B) (regs : Regs B 0 m) (base : m 227 = (src : ℤ))
    (count : m 226 = (↑(x.length+1 : ℕ))) (buf : Source B src x m)
    (tail : Clean (B + 2*(x.length+1)) m) :
    CopyInv B src x 0 (x.length+1) m :=
  ⟨high, Nat.zero_add _, regs, base, count, buf, by simp, by simp, tail⟩

/-- When there is no continuation, the next observation sets the halted
flag without performing another store or charging a fictitious jump. -/
def stopped (z : Exit (Exit Mark)) : State := {z.state with halted := true}

theorem Outcome.fallthrough {H G : Program} {B ret T fee N : ℕ} {s : State}
    {x : List Bool} {total correct : Memory → Prop} {ν : PMF (Exit (Exit Mark))}
    (h : Outcome H G B ret s x T fee total correct ν)
    (last : H[ret + (Clear.code ret).length]? = none) (hn : fee < N) :
    run H N s = ν.map stopped := by
  rw [h.physical.resume N hn.le, PMF.map]
  apply Flow.bind_on
  intro z hz
  obtain ⟨_,_,_,_,cl,_⟩ := h.all z hz
  have fetch : H[z.state.pc]? = none := by rw [cl.pc, last]
  have step : run H 1 z.state = PMF.pure (stopped z) := by
    rw [run_one]
    simp only [step, FasterSVP.RAM.step, cl.live, Bool.false_eq_true, ↓reduceIte, fetch, stopped]
  have k := h.physical.bounded z hz
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ N-z.ticks by omega)
  rw [hl, run_add, step, PMF.pure_bind, run_halted H l _ rfl]
  rfl

/-- One joint bound for fuel, elapsed time and peak growth, with one
extra observation for fall-through. No fee is an operand of the code. -/
def observation (B pc size len T : ℕ) : ℕ := 2 * totalFee B pc size len T + 1

theorem observation_rate {r b p l : ℝ} {B pc len T : Cost}
    (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hl : HasRate len l) (le : l ≤ r) (ht : HasRate T r) (G : Program) :
    HasRate (fun n L => observation (B n L) (pc n L) G.length (len n L) (T n L)) r :=
  succ_rate hr (scale_rate 2 (totalFee_rate hr hb hp (hl.raise le) ht G))

/-- At the end of any prefix, every physical execution at the uniform
fuel is halted with a clean bank and the caller frame intact. The joint
law also records the standalone distribution before erasure. -/
theorem run_at_end {r b l : ℝ} {B len T : Cost}
    (hr : 0 ≤ r) (hb : HasRate B b) (hl : HasRate len l) (le : l ≤ r) (ht : HasRate T r)
    (pre G : Program) :
    ∃ fee : Cost, HasRate fee r ∧
      ∀ (n L : ℕ) (s : State) (x : List Bool) (src t : ℕ) (total correct : Memory → Prop),
      x.length ≤ len n L → t ≤ T n L →
      CopyInv (B n L) src x 0 (x.length+1) s.mem →
      WellFormed s → s.halted = false → s.pc = pre.length →
      Spec.Trial G x t total correct →
      let H := pre ++ program pre.length G
      let ret := boundary (pre.length + 12) G.length
      (∃ ν, Outcome H G (B n L) ret s x t (fee n L) total correct ν ∧
        run H (fee n L) s = ν.map stopped) ∧
      ∀ u ∈ (run H (fee n L) s).support,
        u.halted = true ∧ u.time ≤ s.time + fee n L ∧ u.peak ≤ s.peak + fee n L ∧
        Frame (B n L) s.mem u.mem ∧ Regs (B n L) 0 u.mem ∧ Clean (B n L) u.mem := by
  refine ⟨_, observation_rate hr hb (const_rate pre.length) hl le ht G, ?_⟩
  intro n L s x src t total correct size time init well live start sol H ret
  have pl : Placed H pre.length (program pre.length G) := by
    simpa only [List.append_nil] using program_placed pre G []
  obtain ⟨ν, actual⟩ := program_run pl init well live start sol
  have done := actual.mono (totalFee_mono _ _ _ size time)
  have last : H[ret + (Clear.code ret).length]? = none := by
    apply List.getElem?_eq_none
    rw [Clear.code_length]
    simp only [H, ret, List.length_append, program_length, boundary, stride]
    omega
  have eq := done.fallthrough last (N := observation (B n L) pre.length G.length
    (len n L) (T n L)) (by unfold observation; omega)
  refine ⟨⟨ν, done.mono (by unfold observation; omega), eq⟩, ?_⟩
  intro u hu
  rw [eq] at hu
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  obtain ⟨_,_,_,_,clear,clock,peak⟩ := done.all z hz
  refine ⟨rfl, ?_, ?_, clear.frame, clear.regs, clear.clean⟩ <;>
    simp only [stopped, observation] <;> omega

end CVPRelease.LinkRate
