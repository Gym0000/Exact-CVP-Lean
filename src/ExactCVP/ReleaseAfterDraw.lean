import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseAdaptivePath

/-! # Same-run physical processing after a fixed-size fresh draw -/
namespace CVPRelease.AfterDraw
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main (Window)
open CVPRelease.Flow TapeRAM

variable {α β : Type} {H : Program} {s : State} {k d : ℕ}
  {W : Window} {E D : Finset ℕ} {μ : PMF α} {out : α → State}
  {cap : Adaptive.Charge} {ret : α → State} {bill : α → Adaptive.Charge}

noncomputable def joint (μ : PMF α) (ret : α → State) (k : ℕ)
    (bill : α → Adaptive.Charge) : PMF (Exit α) :=
  μ.map fun a => ⟨a,ret a,k+(bill a).ticks⟩

theorem marginal (μ : PMF α) (ret : α → State) (k : ℕ) (bill : α → Adaptive.Charge) :
    (joint μ ret k bill).map Exit.value = μ := by
  rw [joint,PMF.map_comp]
  exact PMF.map_id _

theorem complete (draw : Call W H s k d E μ out)
    (action : ∀ a, Adaptive.Move H D cap (out a) (ret a) (bill a)) :
    Segment H s (k+cap.ticks) (joint μ ret k bill) := by
  constructor
  · intro y hy
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact Nat.add_le_add_left (action a).bound.1 _
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    change ret a ∈ (run H (k+(bill a).ticks) s).support
    rw [draw.resume]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨a,ha,by rw [(action a).path.run_eq]; simp⟩
  · intro n hn
    conv_lhs => rw [← Nat.add_sub_of_le (by omega : k ≤ n),draw.resume]
    rw [joint,PMF.bind_map]
    apply Flow.bind_on
    intro a _
    have small := (action a).bound.1
    change run H (n-k) (out a) = run H (n-(k+(bill a).ticks)) (ret a)
    conv_lhs =>
      rw [show n-k = (bill a).ticks + (n-(k+(bill a).ticks)) by omega,
        run_add,(action a).path.run_eq,PMF.pure_bind]

theorem return_cost (draw : Call W H s k d E μ out)
    (action : ∀ a, Adaptive.Move H D cap (out a) (ret a) (bill a))
    (wf : WellFormed s) {a : α} (ha : a ∈ μ.support) :
    WellFormed (ret a) ∧ (ret a).halted = false ∧
    SameOutside (E ∪ D) s.mem (ret a).mem ∧
    (ret a).time ≤ s.time + (W.unit H.length*k + cap.time) ∧
    (ret a).peak ≤ s.peak + 2*((ret a).time-s.time) := by
  have x := complete draw action
  have got : ret a ∈ (run H (k+(bill a).ticks) s).support :=
    x.physical ⟨a,ret a,k+(bill a).ticks⟩ ((PMF.mem_support_map_iff ..).mpr ⟨a,ha,rfl⟩)
  refine ⟨Verdict.run_wellFormed _ _ wf got,(action a).path.live,?_,?_,
    peak_le_initial_plus_twice_elapsed H _ s _ wf got⟩
  · intro i hi
    rw [Finset.mem_union] at hi
    exact ((action a).frame _ (fun h => hi (.inr h))).trans
      (draw.frame ha i (fun h => hi (.inl h)))
  · rw [(action a).path.time,← Nat.add_assoc]
    exact Nat.add_le_add (draw.time a) (action a).bound.2

end CVPRelease.AfterDraw
