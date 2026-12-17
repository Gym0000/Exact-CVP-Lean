import ExactCVP.ReleaseReturnMap
import ExactCVP.ReleasePrefixFlow

/-!
# Visiting a fixed list of requests with a single physical code site

The external answer law is a function of the request, while the site
invariant may carry all the previous answers. The evaluator has no
restart operation or hidden source of independent randomness.
-/
noncomputable section
namespace CVPRelease.Traverse
open LinftySVP.Algorithm (State Program WellFormed run)
open CVPRelease.Flow
open Adaptive (Charge)

variable {ι α : Type}

structure Body (ι α : Type) where
  host : Program
  cost : Charge
  law : ι → PMF α
  ready : List ι → State → Prop
  returned : ι → State → Exit α → Prop

variable (D : Body ι α)

structure Turn (i : ι) (is : List ι) (s : State) (y : Exit α) : Prop where
  member : y.state ∈ (run D.host y.ticks s).support
  ready : D.ready is y.state
  post : D.returned i s y
  ticks : y.ticks ≤ D.cost.ticks
  clock : y.state.time ≤ s.time + D.cost.time

inductive Path : List ι → State → Exit (List α) → Prop where
  | nil (s : State) : Path [] s ⟨[],s,0⟩
  | cons {i : ι} {is : List ι} {s : State} {y : Exit α} {z : Exit (List α)}
      (head : Turn D i is s y) (tail : Path is y.state z) :
      Path (i::is) s ⟨y.value::z.value,z.state,y.ticks+z.ticks⟩

structure Step : Prop where
  execute : ∀ i is s, D.ready (i::is) s →
    ∃ μ : PMF (Exit α), Segment D.host s D.cost.ticks μ ∧ μ.map Exit.value = D.law i ∧
      ∀ y ∈ μ.support, D.ready is y.state ∧ D.returned i s y ∧ y.state.time ≤ s.time+D.cost.time

variable {D} {s : State} {xs : List ι} {z : Exit (List α)}

theorem Path.bound (path : Path D xs s z) :
    z.value.length = xs.length ∧ z.ticks ≤ xs.length*D.cost.ticks ∧
    z.state.time ≤ s.time + xs.length*D.cost.time := by
  induction path with
  | nil => simp
  | @cons i is s y z head _ ih =>
    obtain ⟨len,tick,time⟩ := ih
    simp only [List.length_cons,len,Nat.succ_mul]
    have := head.ticks
    have := head.clock
    exact ⟨trivial,by omega,by omega⟩

theorem Path.at_end (path : Path D xs s z) (ready : D.ready xs s) : D.ready [] z.state := by
  induction path with
  | nil => exact ready
  | cons head _ ih => exact ih head.ready

theorem Path.invariant {P : State → Prop} (preserve : ∀ i is s y, Turn D i is s y → P s → P y.state)
    (path : Path D xs s z) (p : P s) : P z.state := by
  induction path with
  | nil => exact p
  | cons h _ ih => exact ih (preserve _ _ _ _ h p)

/-- This relation belongs to a single random run and its residual fuel. -/
structure Execution (D : Body ι α) (xs : List ι) (s : State) (μ : PMF (Exit (List α))) : Prop where
  segment : Segment D.host s (xs.length * D.cost.ticks) μ
  law : μ.map Exit.value = xs.mapM D.law
  valid : ∀ x ∈ μ.support, Path D xs s x

theorem walk (step : Step D) (ready : D.ready xs s) :
    ∃ μ, Execution D xs s μ := by
  induction xs generalizing s with
  | nil =>
    refine ⟨PMF.pure ⟨[],s,0⟩,?_,?_,?_⟩
    · simpa only [List.length_nil,zero_mul] using at_entry D.host s ([] : List α)
    · rw [PMF.pure_map,List.mapM_nil]; rfl
    · intro z hz
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
      exact .nil _
  | cons i is ih =>
    obtain ⟨μ,first,law,done⟩ := step.execute i is s ready
    obtain ⟨suffix,tail⟩ := Adaptive.select_on μ (fun y ν => Execution D is y.state ν)
      (fun y hy => ih (done y hy).1)
    let K := fun y => (suffix y).map (fun z => Exit.mk (y.value :: z.value) z.state z.ticks)
    refine ⟨Flow.sequence μ K,?_,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact first.seq (fun y hy => (tail y hy).segment.map (List.cons y.value))
    · rw [Flow.marginal,List.mapM_cons,← law]
      change μ.bind _ = (μ.map Exit.value).bind _
      rw [PMF.bind_map]
      apply Flow.bind_on
      intro y hy
      simp only [K, PMF.map_comp]
      have e := congrArg (PMF.map (List.cons y.value)) (tail y hy).law
      rw [PMF.map_comp] at e
      exact e
    · intro z hz
      obtain ⟨y,hy,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      obtain ⟨atNext,post,clock⟩ := done y hy
      exact .cons ⟨first.physical y hy,atNext,post,first.bounded y hy,clock⟩ ((tail y hy).valid x hx)

end CVPRelease.Traverse
