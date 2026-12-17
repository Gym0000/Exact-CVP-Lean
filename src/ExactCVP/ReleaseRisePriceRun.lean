import ExactCVP.ReleaseRisePriceVisit

/-! # Pricing one placement and all its physical exits -/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open SpineLaw (Table rank)
open SpineBudget (residual)
open CVPRelease.Flow (Exit)

variable {m n b d unit g : ℕ} {x : Input m n} {P body : Program}
  {entry : State} {μ : PMF (Exit Table)} {e : Exit Table}

/-- The complete observation retains the tick count and actual placement.
The space judgment counts emissions, leaving the original read free of
any allocation increment. -/
structure Priced (x : Input m n) (P body : Program) (entry : State) (d b unit g : ℕ)
    (μ : PMF (Exit Table)) : Prop where
  inputs : Conditions x entry d b
  length : body.length.size ≤ b
  complete : Complete x P body entry unit μ
  cost : RiseLoop.cost x body unit entry.pc ≤ (unit+1)*poly b
  space : ∀ e ∈ μ.support, RiseSpace.Space x g (x.frames.length-1) e.state

theorem execute (c : Conditions x entry d b) (high : 265 ≤ x.firstFree)
    (hl : body.length.size ≤ b) (site : At P entry.pc (program body entry.pc))
    (step : RiseSpace.Single x P body entry unit g) :
    ∃ μ, Priced x P body entry d b unit g μ := by
  obtain ⟨μ,complete,space⟩ := RiseSpace.execute c.start high site step
  exact ⟨μ,c,hl,complete,cost_le c.start c.actual c.bounds c.pc hl unit,space⟩

/-- A caller only needs to handle the requests with the derived widths
and support. The statement still charges all other controller instructions. -/
theorem execute_slot (c : Conditions x entry d b) (high : 265 ≤ x.firstFree)
    (hl : body.length.size ≤ b) (site : At P entry.pc (program body entry.pc))
    (step : Slot x P body entry d b unit g) :
    ∃ μ, Priced x P body entry d b unit g μ :=
  execute c high hl site (single c step)

/-- Pointwise bounds on the same outcome of the stopped physical run. -/
structure Receipt (x : Input m n) (P body : Program) (entry : State) (d b unit g : ℕ)
    (e : Exit Table) : Prop where
  output : Output x body entry unit e.value e.state
  physical : e.state ∈ (run P e.ticks entry).support
  clock : entry.time + e.ticks ≤ e.state.time
  time : e.state.time ≤ entry.time + (unit+1)*poly b
  fuel : e.ticks ≤ (unit+1)*poly b
  frame : SameOutside (changes x.firstFree (free e.state.mem)) entry.mem e.state.mem
  high : 265 ≤ base e.state.mem
  exactGrowth : free e.state.mem ≤ x.firstFree + (x.frames.length-1)*g
  growth : free e.state.mem ≤ x.firstFree + residual n d*g
  limit : free e.state.mem ≤ x.firstFree + n*g
  widths : Ports b g.size e.state.mem
  location : e.state.pc.size ≤ b+9
  supported : Supported x d 0 x.length.1 e.value
  calls : ∀ j (hj : j+1 < x.frames.length),
    Call x P body entry unit j hj e.state e.ticks

namespace Priced

variable (a : Priced x P body entry d b unit g μ)
include a

theorem receipt (he : e ∈ μ.support) :
    Receipt x P body entry d b unit g e := by
  have c := a.inputs
  have out := a.complete.output e he
  obtain ⟨phys,clock,time,fuel,_,tr⟩ := a.complete.charged e he
  obtain ⟨base,growth⟩ := a.space e he
  have cap := growth.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right g (turns_le c.start.variance c.allowed)) _)
  have limit := cap.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right g (show residual n d ≤ n from Nat.sub_le ..)) _)
  have mem : e.value ∈ (x.dist 0).support := by
    rw [← a.complete.path.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨e,he,rfl⟩
  have sup := supported c.start.variance c.allowed x.length.1 mem
  refine ⟨out,phys,clock,time.trans (Nat.add_le_add_left a.cost _),fuel.trans a.cost,
    out.frame c.start,base,growth,cap,limit,ports c.start c.bounds c.fields out.current out.bank
      sup limit,?_,sup,fun _ hj => traversal_call tr hj⟩
  rw [out.location,← return_address]
  exact pc_le c.pc a.length

theorem paid :
    Paid P entry ((unit+1)*poly b) (x.dist 0)
      (fun xs z k => Receipt x P body entry d b unit g ⟨xs,z,k⟩) μ := by
  have path := a.complete.path.weaken a.cost
  exact ⟨path.segment,path.law,fun e he => ⟨a.receipt he,(path.post e he).2⟩⟩

theorem readback :
    μ.map (fun e => readRows (rank x.A x.variance) e.state.mem) =
      RecPlan.build RecPlan.fair n (6 + Regime.logarithm n) x.A x.t x.variance :=
  a.complete.readback

theorem resume {N : ℕ} (h : (unit+1)*poly b ≤ N) :
    run P N entry = μ.bind (fun e => run P (N-e.ticks) e.state) :=
  a.complete.resume N (a.cost.trans h)

end Priced

#print axioms execute
#print axioms execute_slot
#print axioms Priced.receipt
#print axioms Priced.paid
#print axioms Priced.readback
#print axioms Priced.resume
end CVPRelease.RisePrice
