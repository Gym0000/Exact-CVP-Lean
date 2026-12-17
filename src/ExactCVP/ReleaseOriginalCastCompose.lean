import ExactCVP.ReleaseOriginalCastStage

/-!
# One physical builder followed by the original forest

The builder may return at different times, PCs and addresses. A maximum
of actual continuation prices exists because both the typed builder and
the bounded physical segment have finite support.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Program State run step)
open Spec (Basis)
open SpineLaw (Rows rank)
open RecPlan (fair)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n d a b c : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}
    {s : State} {P : Program} {hd : 15*d ≤ n}
    {μ : PMF (Exit (Rows (rank B q)))} {pre : Rows (rank B q) → State → Prop}

theorem finite_step (P : Program) (s : State) : (step P s).support.Finite := by
  unfold step FasterSVP.RAM.step
  split
  · rw [PMF.support_pure]
    exact Set.finite_singleton _
  split
  · rw [PMF.support_pure]
    exact Set.finite_singleton _
  · rw [PMF.support_pure]
    exact Set.finite_singleton _
  · rw [PMF.support_map]
    exact (Set.toFinite _).image _
  · rw [PMF.support_pure]
    exact Set.finite_singleton _

theorem finite_run (P : Program) (s : State) (k : ℕ) : (run P k s).support.Finite := by
  induction k generalizing s with
  | zero =>
    change (PMF.pure s).support.Finite
    rw [PMF.support_pure]
    exact Set.finite_singleton _
  | succ k ih =>
    change ((step P s).bind (run P k)).support.Finite
    rw [PMF.support_bind]
    exact (finite_step P s).biUnion fun u _ => ih u

theorem finite_exits {α : Type} {v : PMF α} {post : α → State → Prop}
    {ν : PMF (Exit α)} (h : Stage P s b v post ν) (hv : v.support.Finite) :
    ν.support.Finite := by
  let states := ⋃ k ∈ Set.Iic b, (run P k s).support
  have fin : states.Finite := (Set.finite_Iic b).biUnion fun k _ => finite_run P s k
  apply Set.Finite.of_injOn (f := fun y => (y.value,y.state,y.ticks)) _ _
    (hv.prod (fin.prod (Set.finite_Iic b)))
  · intro y hy
    have law : y.value ∈ v.support := by
      rw [← h.law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
    exact ⟨law, Set.mem_biUnion (h.segment.bounded y hy) (h.segment.physical y hy),
      h.segment.bounded y hy⟩
  · rintro ⟨x,u,i⟩ _ ⟨y,v,j⟩ _ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    rfl

/-- The only required bridge from the producer is an actual entry to
the fixed code on the same host, at every supported builder exit. -/
def Supplies (P : Program) (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (d a : ℕ)
    (y : Exit (Rows (rank B q))) : Prop :=
  (∃ f g ch G, Input B t q d a f g ch G y.value y.state) ∧
    Guest.Placed P y.state.pc (LayerTables.original y.state.pc)

def Pays (hd : 15*d ≤ n) (P : Program) (B : Basis m n) (t : Fin m → ℚ)
    (q : ℚ) (a c : ℕ) (y : Exit (Rows (rank B q))) : Prop :=
  ∃ f g ch G, ∃ h : Input B t q d a f g ch G y.value y.state, price hd h P = c

/-- The charge bound is attained on a supported builder exit. -/
theorem peak_price (hd : 15*d ≤ n)
    (builder : Stage P s b (RecPlan.build fair n (6+Regime.logarithm n) B t q) pre μ)
    (give : ∀ y ∈ μ.support, Supplies P B t q d a y) :
    ∃ c, (∃ y ∈ μ.support, Pays hd P B t q a c y) ∧
      ∀ y ∈ μ.support, ∃ j ≤ c, Pays hd P B t q a j y := by
  classical
  obtain ⟨x,hx⟩ := μ.support_nonempty
  obtain ⟨_,_,_,_,input⟩ := (give x hx).1
  have fin := finite_exits builder
    (ForestCost.build_finite B t q le_rfl input.positive (6+Regime.logarithm n)).2.1
  let _ : Fintype μ.support := fin.fintype
  let _ : Nonempty μ.support := ⟨⟨x,hx⟩⟩
  have fees : ∀ y : μ.support, ∃ j, Pays hd P B t q a j y := by
    intro y
    obtain ⟨f,g,ch,G,h⟩ := (give y y.property).1
    exact ⟨price hd h P,f,g,ch,G,h,rfl⟩
  choose fee costs using fees
  obtain ⟨y,_,maximal⟩ := Finset.univ.exists_max_image fee Finset.univ_nonempty
  exact ⟨fee y,⟨y,y.property,costs y⟩,fun x hx =>
    ⟨fee ⟨x,hx⟩,maximal _ (Finset.mem_univ _),costs ⟨x,hx⟩⟩⟩

/-- Retain the actual intermediate state, the particular child and
the corresponding local time charge in the composite postcondition. -/
def Returned (hd : 15*d ≤ n) (P : Program) (B : Basis m n) (t : Fin m → ℚ)
    (q : ℚ) (a c : ℕ) (μ : PMF (Exit (Rows (rank B q)))) (xs : Rows n) (u : State) :=
  ∃ y ∈ μ.support, ∃ f g ch G, ∃ h : Input B t q d a f g ch G y.value y.state,
    price hd h P ≤ c ∧ u.time ≤ y.state.time + price hd h P ∧
      Output hd B t q a f y.value y.state xs u

theorem Returned.read {xs : Rows n} {u : State} (r : Returned hd P B t q a c μ xs u) :
    AppendRoots.readback n u.mem = xs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,out⟩ := r
  exact out.read

theorem compose_le (hn : 0 < n) (hd : 15*d ≤ n) (full : LinearIndependent ℚ B.col)
    (builder : Stage P s b (RecPlan.build fair n (6+Regime.logarithm n) B t q) pre μ)
    (site : ∀ y ∈ μ.support, Guest.Placed P y.state.pc (LayerTables.original y.state.pc))
    (bound : ∀ y ∈ μ.support, ∃ j ≤ c, Pays hd P B t q a j y) :
    let answer := GeneralForest.run fair d B t q a (ForestInput.count n 4) 6
    ∃ ν, Stage P s (b+c) answer (Returned hd P B t q a c μ) ν ∧
      ν.map (fun y => AppendRoots.readback n y.state.mem) = answer := by
  intro answer
  have cont : ∀ y ∈ μ.support, pre y.value y.state →
      ∃ ν, Stage P y.state c (law hd B t q a y.value) (Returned hd P B t q a c μ) ν := by
    intro y hy _
    obtain ⟨j,hj,f,g,ch,G,h,rfl⟩ := bound y hy
    obtain ⟨ν,st,_⟩ := execute hn hd full h (site y hy)
    refine ⟨ν,st.segment.weaken hj,st.law,?_⟩
    intro z hz
    obtain ⟨out,time⟩ := st.post z hz
    exact ⟨⟨y,hy,f,g,ch,G,h,hj,time,out⟩,time.trans (Nat.add_le_add_left hj _)⟩
  obtain ⟨ν,st⟩ := builder.follow (law hd B t q a) cont
  rw [bind_eq] at st
  exact ⟨ν,st,observe st fun _ _ r => r.read⟩

theorem compose (hn : 0 < n) (hd : 15*d ≤ n) (full : LinearIndependent ℚ B.col)
    (builder : Stage P s b (RecPlan.build fair n (6+Regime.logarithm n) B t q) pre μ)
    (give : ∀ y ∈ μ.support, Supplies P B t q d a y) :
    let answer := GeneralForest.run fair d B t q a (ForestInput.count n 4) 6
    ∃ c, (∃ y ∈ μ.support, Pays hd P B t q a c y) ∧
      (∀ y ∈ μ.support, ∃ j ≤ c, Pays hd P B t q a j y) ∧
      ∃ ν, Stage P s (b+c) answer (Returned hd P B t q a c μ) ν ∧
        ν.map (fun y => AppendRoots.readback n y.state.mem) = answer := by
  obtain ⟨c,attained,bound⟩ := peak_price hd builder give
  exact ⟨c,attained,bound,compose_le hn hd full builder (fun y hy => (give y hy).2) bound⟩

#print axioms finite_exits
#print axioms peak_price
#print axioms compose_le
#print axioms compose
end CVPRelease.OriginalCast
