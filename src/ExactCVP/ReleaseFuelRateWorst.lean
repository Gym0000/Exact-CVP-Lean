import ExactCVP.ReleaseFuelRateOriginal

/-!
# Actual worst-case clocks over the original input class

The observable need only exhibit a supported prefix ending no later than
the first return. The call need not have returned yet. Unused input sizes
give an empty set of observations and hence supremum zero.
-/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State run)
open CVP.Parameters (Schedule Cost HasRate Fits alpha)
open Spec (Basis Coeff cvpBits)
open ForestInput (moving)
open Finset (range)

variable {m n L P f g N i k : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {st : CVPBase.LLLState m n} {sch : Schedule} {U : Cost} {S H : Program}
    {tags : Tags n} {sites : ℕ → Site} {us : List (Coeff n)} {roots : ℕ → List (Coeff n)}
    {F : ℕ → ℕ} {hosts : ℕ → Program} {x y z : ℕ → State} {ticks : ℕ → ℕ}
    {s u v : State} {c : Call} {ρ δ : ℝ}

/-- Only observable host behavior. There is no budget or output condition. -/
structure Observation (H : Program) (s u : State) (i : ℕ) : Prop where
  seen : u ∈ (run H i s).support
  first : ∀ j < i, ∀ v ∈ (run H j s).support, v.pc ≠ s.pc+790

theorem Placed.observe (h : Placed c H s u k) : Observation H s u k :=
  ⟨h.member,fun j lt v hv => (h.inside j lt v hv).2.1.ne⟩

theorem Placed.compare (h : Placed c H s u k) (o : Observation H s v i) :
    i ≤ k ∧ i ≤ v.time - s.time ∧ v.time ≤ u.time ∧
    (v.pc = s.pc+790 → i = k ∧ v = u) := by
  have le : i ≤ k := Nat.le_of_not_gt fun gt => o.first _ gt _ h.member h.pc
  have pre := h.during _ le _ o.seen
  refine ⟨le,by have := PublicCopy.live_ticks o.seen pre.1; omega,pre.2.2.1,fun pc => ?_⟩
  have eq := le.eq_or_lt.resolve_right fun lt => (h.inside i lt v o.seen).2.1.ne pc
  subst i
  exact ⟨rfl,(PMF.mem_support_pure_iff _ _).mp (h.law ▸ o.seen)⟩

/-- The time argument of this predicate is measured in actual host
states. All input lengths are measured before greedy preprocessing. -/
inductive Seen (sch : Schedule) (n L P f g : ℕ) : ℕ → Prop
  | scan {m N : ℕ} {B : Basis m n} {t : Fin m → ℚ} {S : Program} {U : Cost}
      {st : CVPBase.LLLState m n} {us : List (Coeff n)} {tags : Tags n}
      {sites : ℕ → Site} {roots : ℕ → List (Coeff n)} {F : ℕ → ℕ}
      {hosts : ℕ → Program} {x y : ℕ → State} {ticks : ℕ → ℕ}
      (wire : (cvpBits B t).length = L)
      (ok : Regime.Valid sch n) (ind : LinearIndependent ℚ B.col)
      (state : st ∈ (Greedy.law B (Driver.rounds n) S U).support)
      (move : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
      (order : Scan st.basis t sch us tags sites roots N)
      (allocation : Allocation (calls st.basis t sch us tags sites roots) F N P f g)
      (load : ∀ i < N, Loaded (calls st.basis t sch us tags sites roots i) (x i))
      (here : ∀ i < N, Guest.Placed (hosts i) (x i).pc (ListFuel.program (x i).pc))
      (part : ∀ i < N, Observation (hosts i) (x i) (y i) (ticks i)) :
      Seen sch n L P f g (∑ i ∈ range N, elapsed x y i)

theorem Seen.bound {T : ℕ} (h : Seen sch n L P f g T) :
    T ≤ originalPrice sch n L P f g := by
  cases h with
  | @scan m N B t S U st us tags sites roots F hosts x y ticks wire ok ind state move
      order allocation load here part =>
    subst L
    obtain ⟨z,k,run⟩ := grid_schedule ok ind state move order allocation load here
    have comp (i : ℕ) (hi : i < N) := (run.physical.paths i hi).compare (part i hi)
    have sums := run.prefix_cost le_rfl
    exact (Finset.sum_le_sum (fun i hi =>
      Nat.sub_le_sub_right (comp i (Finset.mem_range.mp hi)).2.2.1 (x i).time)).trans
        (sums.2.1.trans sums.2.2.1)

/-- This supremum is used for analysis only. The independent executable
budget originalPrice is a proved upper bound for every element. -/
noncomputable def worst (sch : Schedule) (n L P f g : ℕ) :=
  sSup {T | Seen sch n L P f g T}

theorem worst_le (sch : Schedule) (n L P f g : ℕ) :
    worst sch n L P f g ≤ originalPrice sch n L P f g :=
  csSup_le' (fun _ mem => Seen.bound mem)

theorem Seen.le_worst {T : ℕ} (h : Seen sch n L P f g T) : T ≤ worst sch n L P f g :=
  le_csSup ⟨originalPrice sch n L P f g,fun _ mem => Seen.bound mem⟩ h

/-- From raw entries alone, construct observations realizing all the
complete calls, then charge any prefix to the same worst-case family. -/
theorem GridExecution.observed
    (ok : Regime.Valid sch n) (ind : LinearIndependent ℚ B.col)
    (state : st ∈ (Greedy.law B (Driver.rounds n) S U).support)
    (move : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (h : GridExecution st.basis t sch us tags sites roots (cvpBits B t).length P f g N F
      hosts x z ticks) (le : i ≤ N) :
    (∑ j ∈ range i, ticks j) ≤ ∑ j ∈ range i, elapsed x z j ∧
    (∑ j ∈ range i, elapsed x z j) ≤ worst sch n (cvpBits B t).length P f g := by
  have alloc := h.allocation
  have a : Allocation (calls st.basis t sch us tags sites roots) F i P f g :=
    ⟨fun _ hj => alloc.pc _ (hj.trans_le le),fun _ hj => alloc.source _ (hj.trans_le le),
      alloc.initial,fun _ hj => alloc.base _ (hj.trans_le le),fun _ hj => alloc.next _ (hj.trans_le le)⟩
  have path (j : ℕ) (hj : j < i) := h.physical.paths j (hj.trans_le le)
  refine ⟨(h.prefix_cost le).1,Seen.le_worst (.scan (hosts := hosts) (ticks := ticks)
    rfl ok ind state move (h.scan.take le) a (fun j hj => (path j hj).ready.toLoaded)
      ?_ (fun j hj => (path j hj).observe))⟩
  intro j hj
  obtain ⟨_,_,_,_,r,_⟩ := (path j hj).stages
  exact r.first.here

/-- One fixed polynomial degree works uniformly over all inputs, hosts,
clock prefixes, sites, draws, and tags. Only the separately bounded
external RAM work is added after taking the supremum. -/
theorem worst_rate {PC Init G E : Cost} (fit : Fits sch ρ δ)
    (pc : HasRate PC 0) (init : HasRate Init 0)
    (gap : HasRate (fun n L => (G n L).size) 0) (external : HasRate E (1-alpha sch)) :
    let T := fun n L => worst sch n L (PC n L) (Init n L) (G n L)
    HasRate T (directExponent sch) ∧ HasRate (fun n L => T n L + E n L) (1-alpha sch) := by
  intro T
  have raw : HasRate T (directExponent sch) :=
    (original_rates fit pc init gap).2.2.1.mono fun _ _ => worst_le ..
  exact ⟨raw,(raw.raise (savings fit).2.1).add external⟩

#print axioms Placed.compare
#print axioms Seen.bound
#print axioms worst_le
#print axioms GridExecution.observed
#print axioms worst_rate

end CVPRelease.FuelRate
