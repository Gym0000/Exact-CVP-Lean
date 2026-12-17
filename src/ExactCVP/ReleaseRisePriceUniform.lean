import ExactCVP.ReleaseRisePriceRate

/-! # From the symbolic prices to supported physical observations -/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (At)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Cost HasRate Schedule Fits alpha gamma cold hot)
open SpineLaw (Table)
open SpineBudget (Reduction rowLimit)
open ScalarBounds (signedBits)

variable {m n L unit g : ℕ} {x : Input m n} {P body : Program}
  {entry : State} {μ : PMF (Exit Table)} {e : Exit Table}
  {B U G : Cost} {D E : ℕ → ℕ} {s ρ δ : ℝ} {c : Schedule}

/-- A binary bound for the final pointer, also bounding every visited address. -/
theorem final_le {a : ℕ} (w : Bounds x (B n L)) (hg : g ≤ allowance D G n L)
    (ha : a ≤ x.firstFree + n*g) : a.size ≤ finalBits B G n L :=
  (address_size w.first w.rank ha).trans
    (Nat.succ_le_succ (Nat.add_le_add_left (increment_le (G:=G) (d:=D n) hg) _))

theorem signed_le {v : Memory} (hg : g ≤ allowance D G n L)
    (p : Ports (B n L) g.size v) (i : ℕ)
    (hi : (160 ≤ i ∧ i ≤ 168) ∨ (170 ≤ i ∧ i ≤ 179) ∨ i = 205 ∨ i = 217 ∨ i = 218) :
    signedBits (v i) ≤ portBits B G n L := by
  rw [signed_eq]
  exact Nat.succ_le_succ ((p.magnitudes i hi).trans (Nat.add_le_add_left
    (Nat.succ_le_succ (Nat.add_le_add_left (increment_le (G:=G) (d:=D n) hg) _)) _))

/-- Uniform numerical bounds include the supported calls on the path to
this exit, with no separate hypothesis on their incoming free addresses. -/
structure Observation (D : ℕ → ℕ) (B U G : Cost) (L : ℕ) (x : Input m n)
    (P body : Program) (entry : State) (unit g : ℕ) (e : Exit Table) : Prop where
  receipt : Receipt x P body entry (D n) (B n L) unit g e
  elapsed : e.state.time ≤ entry.time + fee D B U n L
  ticks : e.ticks ≤ fee D B U n L
  allocated : free e.state.mem ≤ x.firstFree + growth D G n L
  cursor : (free e.state.mem).size ≤ finalBits B G n L
  signed : ∀ i, (160 ≤ i ∧ i ≤ 168) ∨ (170 ≤ i ∧ i ≤ 179) ∨ i = 205 ∨ i = 217 ∨ i = 218 →
    signedBits (e.state.mem i) ≤ portBits B G n L
  visits : ∀ j (hj : j+1 < x.frames.length),
    ∃ k xs s u y w t,
      Trail x P body entry unit (j+1) hj xs s k ∧
      Turn x P body entry unit j hj xs s u y w ∧
      e.ticks = k + (scanTicks x (j+1) + (y.ticks+1)) + t ∧
      e.state ∈ (run P t w).support ∧ Active x (D n) (B n L) g j hj xs u ∧
      free u.mem ≤ free e.state.mem ∧ (free u.mem).size ≤ finalBits B G n L ∧
      ∀ i, (160 ≤ i ∧ i ≤ 168) ∨ (170 ≤ i ∧ i ≤ 179) ∨ i = 205 ∨ i = 217 ∨ i = 218 →
        signedBits (u.mem i) ≤ portBits B G n L

theorem Priced.observation (p : Priced x P body entry (D n) (B n L) unit g μ)
    (hu : unit ≤ allowance D U n L) (hg : g ≤ allowance D G n L) (he : e ∈ μ.support) :
    Observation D B U G L x P body entry unit g e := by
  have r := p.receipt he
  have bound : (unit+1)*poly (B n L) ≤ fee D B U n L :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hu)
  have endBits := final_le p.inputs.bounds hg r.limit
  refine ⟨r,r.time.trans (Nat.add_le_add_left bound _),r.fuel.trans bound,
    r.limit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _),
    endBits,signed_le hg r.widths,?_⟩
  intro i hi
  obtain ⟨k,xs,v,u,y,w,t,prev,turn,eq,path,le,a,_⟩ :=
    Call.active p.inputs (r.calls i hi) r.limit
  exact ⟨k,xs,v,u,y,w,t,prev,turn,eq,path,a,le,(Nat.size_le_size le).trans endBits,
    signed_le hg a.widths⟩

/-- The controller is charged once at the original indices. The physical
run may be continued at any common observation time covering that price. -/
theorem uniform (c : Conditions x entry (D n) (B n L)) (high : 265 ≤ x.firstFree)
    (hl : body.length.size ≤ B n L) (site : At P entry.pc (program body entry.pc))
    (step : RiseSpace.Single x P body entry unit g)
    (hu : unit ≤ allowance D U n L) (hg : g ≤ allowance D G n L) :
    ∃ μ, Priced x P body entry (D n) (B n L) unit g μ ∧
      RiseLoop.cost x body unit entry.pc ≤ fee D B U n L ∧
      (∀ e ∈ μ.support, Observation D B U G L x P body entry unit g e) ∧
      ∀ N ≥ fee D B U n L, run P N entry = μ.bind (fun e => run P (N-e.ticks) e.state) := by
  obtain ⟨μ,p⟩ := execute c high hl site step
  have bound : (unit+1)*poly (B n L) ≤ fee D B U n L :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hu)
  exact ⟨μ,p,p.cost.trans bound,fun _ he => p.observation hu hg he,
    fun _ le => p.resume (bound.trans le)⟩

/-- Rates at the residual exponent and the looser original driver exponent. -/
structure Rates (D : ℕ → ℕ) (B U G : Cost) (s : ℝ) : Prop where
  time : HasRate (fee D B U) (1-16*s)
  alloc : HasRate (growth D G) (1-16*s)
  driverTime : HasRate (fee D B U) (1-s)
  driverAlloc : HasRate (growth D G) (1-s)
  pointer : HasRate (finalBits B G) 0
  signed : HasRate (portBits B G) 0
  meter : HasRate (fun n L => argBits (B n L) (incrementBits G n L)) 0

theorem rates (red : Reduction D E s) (hb : HasRate B 0)
    (hu : HasRate U 0) (hg : HasRate G 0) : Rates D B U G s := by
  have le : 1-16*s ≤ 1-s := by linarith only [red.nonneg]
  have t := fee_rate red hb hu
  have a := growth_rate red hg
  exact ⟨t,a,t.raise le,a.raise le,finalBits_rate hb hg,portBits_rate hb hg,
    argBits_rate hb (increment_rate hg)⟩

theorem scheduled (fit : Fits c ρ δ) (hb : HasRate B 0)
    (hu : HasRate U 0) (hg : HasRate G 0) :
    Rates (cold c) B U G (alpha c) ∧ Rates (hot c) B U G (gamma c) :=
  ⟨rates (SpineBudget.direct_reduction fit) hb hu hg,
    rates (SpineBudget.hot_reduction fit) hb hu hg⟩

/-- Small external lengths need no special convention, and zero work
may be recorded at sizes with no legal inputs or no chosen observation. -/
def Measured (D : ℕ → ℕ) (B U G T A W : Cost) : Prop :=
  ∀ n L, (T n L = 0 ∧ A n L = 0 ∧ W n L = 0) ∨
    ∃ (m : ℕ) (x : Input m n) (P body : Program) (entry : State) (unit g : ℕ)
      (μ : PMF (Exit Table)) (e : Exit Table),
      Priced x P body entry (D n) (B n L) unit g μ ∧ e ∈ μ.support ∧
      unit ≤ allowance D U n L ∧ g ≤ allowance D G n L ∧
      T n L ≤ RiseLoop.cost x body unit entry.pc ∧
      A n L ≤ free e.state.mem - x.firstFree ∧ W n L ≤ (free e.state.mem).size

theorem Rates.measured {T A W : Cost} (r : Rates D B U G s) (h : Measured D B U G T A W) :
    HasRate T (1-16*s) ∧ HasRate A (1-16*s) ∧ HasRate W 0 := by
  have le (n L : ℕ) : T n L ≤ fee D B U n L ∧ A n L ≤ growth D G n L ∧
      W n L ≤ finalBits B G n L := by
    rcases h n L with zero | ⟨m,x,P,body,entry,unit,g,μ,e,p,he,hu,hg,t,a,w⟩
    · rw [zero.1,zero.2.1,zero.2.2]
      exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    have o := p.observation hu hg he
    have := o.allocated
    exact ⟨(t.trans p.cost).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hu)),
      by omega,w.trans o.cursor⟩
  exact ⟨r.time.mono (fun n L => (le n L).1),r.alloc.mono (fun n L => (le n L).2.1),
    r.pointer.mono (fun n L => (le n L).2.2)⟩

#print axioms final_le
#print axioms signed_le
#print axioms Priced.observation
#print axioms uniform
#print axioms scheduled
#print axioms Rates.measured
end CVPRelease.RisePrice
