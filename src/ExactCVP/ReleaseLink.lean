import ExactCVP.ReleaseInvoke
import ExactCVP.ReleaseMemoryStep
import ExactCVP.ReleaseFresh
import ExactCVP.ReleaseControl
import ExactCVP.ReleaseAlu

/-!
# A clock-aware embedding theorem for all instructions of the public RAM

An arbitrary finite program is compiled at an actual address. The result
enters the continuation with its physical clock, peak and memory. No bound
on individual guest words or on the numerical value of addresses is needed.
-/
namespace CVPRelease.Link
open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Simulation CVPRelease.Flow
open scoped ENNReal

variable {H G : Program} {base F T : ℕ} {s : State} {x : List Bool} {xs : List ℕ}
    {total correct : Memory → Prop}

theorem one (pl : Placed H base (Compile.program base G)) :
    One H G base F := by
  intro z t h
  cases live : z.guest.halted with
  | true => exact idle H h live
  | false =>
    cases fetch : G[z.guest.pc]? with
    | none => exact past_end H h live fetch
    | some op =>
      cases op with
      | const d v => exact Fresh.const_step pl h live fetch
      | add d a b => exact Alu.add_step pl h live fetch
      | sub d a b => exact Alu.sub_step pl h live fetch
      | mul d a b => exact Alu.mul_step pl h live fetch
      | ediv d a b => exact Alu.ediv_step pl h live fetch
      | emod d a b => exact Alu.emod_step pl h live fetch
      | load d a => exact Transfer.load_step pl h live fetch
      | store a b => exact Transfer.store_step pl h live fetch
      | jmpPos a j => exact Control.jmpPos_step pl h live fetch
      | randBit d => exact Fresh.randBit_step pl h live fetch
      | halt => exact Control.halt_step pl h live fetch

theorem run_placed (pl : Placed H base (Compile.program base G)) {z : Mark}
    (h : Inv G base F z s) (k : ℕ) : Realizes H G base F z s k :=
  (one pl).run h k

theorem trial (pl : Placed H base (Compile.program base G))
    (entry : Invoke.Entry F base s x xs)
    (sol : Spec.Trial G x T total correct) :
    ∃ μ : PMF (Exit Mark), Invoke.Contract H G F base s x xs T total μ ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | correct y.value.guest.mem} :=
  Invoke.invoke (one pl) entry sol

theorem embedded (pre G post : Program) (entry : Invoke.Entry F pre.length s x xs)
    (sol : Spec.Trial G x T total correct) :
    let P := pre ++ Compile.program pre.length G ++ post
    ∃ μ : PMF (Exit Mark), Invoke.Contract P G F pre.length s x xs T total μ ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | correct y.value.guest.mem} ∧
      (∀ y ∈ μ.support, P[y.state.pc]? = post[0]?) ∧
      ∀ n ≥ 16*(T+1), run P n s =
        μ.bind (fun y => run P (n-y.ticks) y.state) := by
  intro P
  obtain ⟨μ,hμ,prob⟩ := trial (Control.program_placed pre G post) entry sol
  refine ⟨μ,hμ,prob,?_,hμ.physical.resume⟩
  intro y hy
  rw [(hμ.returned y hy).1]
  exact Control.return_fetch pre G post

end CVPRelease.Link
