import ExactCVP.ReleaseAdaptiveTree

/-!
# Postprocessing at variable breakpoints

The function selected from a deterministic execution certificate is used
only to name the endpoint of a proof. The machine transition is fixed and
need not observe any proof-time labels.
-/
noncomputable section
namespace CVPRelease.Flow
open LinftySVP.Algorithm (Program State run)
open Adaptive (Charge Move)

variable {α β : Type} {H : Program} {s : State} {b : ℕ} {μ : PMF (Exit α)}
    {cap : Charge} {E : Finset ℕ}

def append (f : α → β) (x : Exit α) (z : State × Charge) : Exit β :=
  ⟨f x.value,z.1,x.ticks+z.2.ticks⟩

theorem postprocess (seg : Segment H s b μ) (f : α → β)
    (post : Exit α → State → Charge → Prop)
    (step : ∀ x ∈ μ.support, ∃ u d, Move H E cap x.state u d ∧ post x u d) :
    ∃ ν : PMF (Exit β), Segment H s (b+cap.ticks) ν ∧
      ν.map Exit.value = (μ.map Exit.value).map f ∧
      ∀ y ∈ ν.support, ∃ x ∈ μ.support, ∃ d,
        Move H E cap x.state y.state d ∧ post x y.state d ∧
        y.ticks = x.ticks + d.ticks ∧ y.value = f x.value := by
  obtain ⟨g, hg⟩ := Adaptive.select_on μ (fun x (z : State × Charge) =>
    Move H E cap x.state z.1 z.2 ∧ post x z.1 z.2) (by
      intro x hx
      obtain ⟨u,d,good⟩ := step x hx
      exact ⟨(u,d),good⟩)
  refine ⟨μ.map (fun x => append f x (g x)), ?_,?_,?_⟩
  · constructor
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact Nat.add_le_add (seg.bounded x hx) (hg x hx).1.bound.1
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      change (g x).1 ∈ (run H (x.ticks+(g x).2.ticks) s).support
      rw [LinftySVP.Algorithm.run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨_,seg.physical x hx,by
        rw [(hg x hx).1.path.run_eq]; simp⟩
    · intro N hN
      rw [seg.resume N (by omega),PMF.bind_map]
      apply bind_on
      intro x hx
      change run H (N-x.ticks) x.state = run H (N-(x.ticks+(g x).2.ticks)) (g x).1
      have := seg.bounded x hx
      have := (hg x hx).1.bound.1
      conv_lhs =>
        rw [show N-x.ticks = (g x).2.ticks + (N-(x.ticks+(g x).2.ticks)) by omega,
          LinftySVP.Algorithm.run_add,(hg x hx).1.path.run_eq,PMF.pure_bind]
  · rw [PMF.map_comp,PMF.map_comp]; rfl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨x,hx,_,(hg x hx).1,(hg x hx).2,rfl,rfl⟩

end CVPRelease.Flow
