import ExactCVP.ReleaseFlow

/-! # Placing a deterministic prologue in front of a random return -/
namespace CVPRelease.Flow
open LinftySVP.Algorithm

variable {α : Type} {H : Program} {s t : State} {k B : ℕ} {ν : PMF (Exit α)}

theorem Segment.prepend (p : run H k s = PMF.pure t) (h : Segment H t B ν) :
    Segment H s (k+B) (ν.map (Exit.after k)) := by
  constructor
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact Nat.add_le_add_left (h.bounded y hy) k
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    change y.state ∈ (run H (k+y.ticks) s).support
    rw [run_add, p, PMF.pure_bind]
    exact h.physical y hy
  · intro n hn
    rw [PMF.bind_map]
    conv_lhs =>
      rw [← Nat.add_sub_of_le (show k ≤ n by omega), run_add, p, PMF.pure_bind,
        h.resume (n-k) (by omega)]
    simp only [Function.comp_def, Exit.after, Nat.sub_sub]

theorem Segment.weaken (h : Segment H s k ν) (hB : k ≤ B) :
    Segment H s B ν :=
  ⟨fun x hx => (h.bounded x hx).trans hB,h.physical,
    fun n hn => h.resume n (hB.trans hn)⟩

theorem Segment.map {β : Type} (h : Segment H s B ν) (f : α → β) :
    Segment H s B (ν.map (fun x => Exit.mk (f x.value) x.state x.ticks)) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact h.bounded y hy
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact h.physical y hy
  · intro n hn
    rw [PMF.bind_map]
    exact h.resume n hn

end CVPRelease.Flow
