import ExactCVP.ReleaseIssuedClipTail

/-! # Support-dependent, deterministic postprocessing of a physical segment -/

namespace CVPRelease.IssuedClip.Flow

open LinftySVP.Algorithm (Program State run run_add)
open CVPRelease.Flow (Exit Segment bind_on)

variable {α β : Type} {H : Program} {s t : State} {B C k : ℕ} {μ : PMF (Exit α)}

theorem pure_segment (law : run H k s = PMF.pure t) (hk : k ≤ C) (b : β) :
    Segment H s C (PMF.pure (Exit.mk b t k)) := by
  have h := (CVPRelease.Flow.at_entry H t b).prepend law
  rw [PMF.pure_map, Nat.add_zero] at h
  exact h.weaken hk

theorem map_on {f g : α → β} {ν : PMF α}
    (h : ∀ x ∈ ν.support, f x = g x) : ν.map f = ν.map g := by
  rw [PMF.map,PMF.map]
  exact bind_on (fun x hx => congrArg PMF.pure (h x hx))

/-- The continuation is chosen only on the support and keeps the actual
additional ticks. Its mathematical value is read from its physical exit.
The extra relation R can record intermediate visits and exact bills. -/
theorem postprocess (seg : Segment H s B μ) (read : State → β) (f : α → β)
    (R : Exit α → State → ℕ → Prop)
    (next : ∀ x ∈ μ.support, ∃ v k, run H k x.state = PMF.pure v ∧ k ≤ C ∧
      read v = f x.value ∧ R x v k) :
    ∃ g : Exit α → Exit β, Segment H s (B+C) (μ.map g) ∧
      (μ.map g).map Exit.value = (μ.map Exit.value).map f ∧
      ∀ x ∈ μ.support, (g x).value = read (g x).state ∧ (g x).value = f x.value ∧
        ∃ k, (g x).ticks = x.ticks + k ∧ R x (g x).state k := by
  classical
  have available (x : Exit α) : ∃ v k, x ∈ μ.support →
      run H k x.state = PMF.pure v ∧ k ≤ C ∧ read v = f x.value ∧ R x v k := by
    by_cases hx : x ∈ μ.support
    · obtain ⟨v,j,h⟩ := next x hx
      exact ⟨v,j,fun _ => h⟩
    · exact ⟨x.state,0,fun hit => (hx hit).elim⟩
  choose v j valid using available
  let step := fun x => Exit.mk (read (v x)) (v x) (j x)
  let g := fun x => (step x).after x.ticks
  have cont (x : Exit α) (hx : x ∈ μ.support) : Segment H x.state C (PMF.pure (step x)) :=
    pure_segment (valid x hx).1 (valid x hx).2.1 _
  have physical := seg.seq cont
  simp only [CVPRelease.Flow.sequence, PMF.pure_map] at physical
  refine ⟨g,physical,?_,fun x hx => ⟨rfl,(valid x hx).2.2.1,j x,rfl,(valid x hx).2.2.2⟩⟩
  rw [PMF.map_comp,PMF.map_comp]
  exact map_on fun x hx => (valid x hx).2.2.1

end CVPRelease.IssuedClip.Flow
