import ExactCVP.ReleaseOnlineLimit
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseSearchJoin

/-!
# A single metered left-to-right traversal with an abort edge

The per-item preparation allowance is paid on every inspected item,
including the first rejection. The larger query allowance is purchased
only after a successful comparison. Earlier queries on a discarded
prefix are charged to the original budget.
-/
namespace CVPRelease.OnlineLimit
open LinftySVP.Algorithm (State Program)
open FlagImage (Local Stage)
open CVPRelease.Flow (Exit)
variable {ι α σ β : Type}

structure Plan (ι α σ β : Type) where
  host : Program
  ask : ι → PMF α
  update : σ → α → σ
  answer : σ → Option β
  cost : ι → ℕ
  setup : ι → ℕ
  unit : ℕ
  exitCost : ℕ
  input : List ι → ℕ → σ → State → Prop
  output : Option β → State → Prop

namespace Plan

variable (p : Plan ι α σ β)

def price (is : List ι) (b : ℕ) := (is.map p.setup).sum + b*p.unit + p.exitCost

def finished := p.input []

/-- Every accepted pass also performs the real back edge. The failure
path must return a physical failure, even if an earlier pass won. -/
structure Cases : Prop where
  finish : ∀ b s z, p.input [] b s z → ∃ v, Local p.host z v p.exitCost ∧ p.output (p.answer s) v
  reject : ∀ i is b s z, p.input (i::is) b s z → b < p.cost i →
    ∃ v, Local p.host z v (p.setup i + p.exitCost) ∧ p.output none v
  accept : ∀ i is b s z, p.input (i::is) b s z → p.cost i ≤ b →
    ∃ μ, Stage p.host z (p.setup i + p.cost i*p.unit) (p.ask i)
      (fun y v => p.input is (b-p.cost i) (p.update s y) v) μ

theorem price_cons {i : ι} {is : List ι} {b : ℕ} (ok : p.cost i ≤ b) :
    p.price (i::is) b = (p.setup i+p.cost i*p.unit) + p.price is (b-p.cost i) := by
  rw [price,price,List.map_cons,List.sum_cons,Nat.sub_mul]
  have := Nat.mul_le_mul_right p.unit ok
  omega

theorem execute (h : p.Cases) (is : List ι) (b : ℕ) (s : σ) (z : State)
    (input : p.input is b s z) :
    ∃ μ, Stage p.host z (p.price is b)
      (loop p.ask p.cost p.update p.answer is b s) p.output μ := by
  induction is generalizing b s z with
  | nil =>
    obtain ⟨v,localRun,out⟩ := h.finish b s z input
    obtain ⟨μ,done⟩ := Stage.point localRun _ out
    exact ⟨μ,SearchFork.weaken done (Nat.le_add_left ..)⟩
  | cons i is ih =>
    rw [loop]
    by_cases ok : p.cost i ≤ b
    · rw [ite_eq_left ok,price_cons _ ok]
      obtain ⟨μ,step⟩ := h.accept i is b s z input ok
      exact step.follow (fun y => loop p.ask p.cost p.update p.answer is (b-p.cost i)
        (p.update s y)) (fun y _ more => ih _ _ y.state more)
    · rw [ite_eq_right ok]
      obtain ⟨v,localRun,out⟩ := h.reject i is b s z input (lt_of_not_ge ok)
      obtain ⟨μ,done⟩ := Stage.point localRun _ out
      exact ⟨μ,SearchFork.weaken done (by rw [price,List.map_cons,List.sum_cons];omega)⟩

theorem checked (h : p.Cases) (is : List ι) (b : ℕ) (s : σ) (z : State)
    (input : p.input is b s z) :
    ∃ μ, Stage p.host z (p.price is b)
      (if (is.map p.cost).sum ≤ b then
        (Split.drawAll p.ask is).map (fun ys => p.answer (ys.foldl p.update s))
       else PMF.pure none) p.output μ := by
  rw [← law]
  exact p.execute h is b s z input

end Plan

#print axioms Plan.price_cons
#print axioms Plan.execute
#print axioms Plan.checked
end CVPRelease.OnlineLimit
