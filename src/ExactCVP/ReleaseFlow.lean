import ExactCVP.ReleaseGuest

/-!
# Coupled charged segments of one fixed RAM

The observation bound is not passed to the machine. A certificate keeps the
return state and actual elapsed ticks jointly with a mathematical value. The
continuation operates on that state and the remaining observation budget.
-/
noncomputable section
namespace CVPRelease.Flow
open LinftySVP.Algorithm

structure Exit (α : Type) where
  value : α
  state : State
  ticks : ℕ

variable {α β : Type} {P : Program} {s : State} {B C : ℕ}

def Exit.after (i : ℕ) (x : Exit α) : Exit α := ⟨x.value, x.state, i + x.ticks⟩

/-- The second condition rules out decompositions by fictional return states. -/
structure Segment (P : Program) (s : State) (B : ℕ) (μ : PMF (Exit α)) : Prop where
  bounded : ∀ x ∈ μ.support, x.ticks ≤ B
  physical : ∀ x ∈ μ.support, x.state ∈ (run P x.ticks s).support
  resume : ∀ N ≥ B, run P N s = μ.bind (fun x => run P (N-x.ticks) x.state)

theorem at_entry (P : Program) (s : State) (v : α) :
    Segment P s 0 (PMF.pure (Exit.mk v s 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
    exact le_rfl
  · intro x hx
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  · intro N _
    rw [PMF.pure_bind]
    rfl

theorem exact_run {μ : PMF α} {f : α → State} {k : ℕ}
    (eq : run P k s = μ.map f) (hk : k ≤ B) :
    Segment P s B (μ.map fun a => Exit.mk a (f a) k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact hk
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    change f a ∈ (run P k s).support
    rw [eq]
    exact (PMF.mem_support_map_iff ..).mpr ⟨a,ha,rfl⟩
  · intro N hn
    rw [PMF.bind_map]
    conv_lhs => rw [← Nat.add_sub_of_le (hk.trans hn), run_add, eq, PMF.bind_map]
    rfl

theorem bind_on {γ : Type} {q : PMF α} {f g : α → PMF γ}
    (h : ∀ x ∈ q.support, f x = g x) : q.bind f = q.bind g := by
  apply PMF.ext
  intro a
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ q.support
  · rw [h x hx]
  · simp [show q x = 0 from not_ne_iff.mp hx]

def sequence (μ : PMF (Exit α)) (ν : Exit α → PMF (Exit β)) : PMF (Exit β) :=
  μ.bind fun x => (ν x).map (Exit.after x.ticks)

theorem Segment.seq {μ : PMF (Exit α)} {ν : Exit α → PMF (Exit β)}
    (h : Segment P s B μ) (next : ∀ x ∈ μ.support, Segment P x.state C (ν x)) :
    Segment P s (B+C) (sequence μ ν) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hx⟩ := (PMF.mem_support_bind_iff ..).mp hx
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact Nat.add_le_add (h.bounded _ hy) ((next _ hy).bounded _ hz)
  · intro x hx
    obtain ⟨y, hy, hx⟩ := (PMF.mem_support_bind_iff ..).mp hx
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    change z.state ∈ (run P (y.ticks+z.ticks) s).support
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr
      ⟨y.state, h.physical y hy, (next _ hy).physical z hz⟩
  · intro N hn
    rw [h.resume N (by omega), sequence, PMF.bind_bind]
    apply bind_on
    intro x hx
    have := h.bounded x hx
    rw [(next _ hx).resume (N-x.ticks) (by omega), PMF.bind_map]
    simp only [Function.comp_def, Exit.after, Nat.sub_sub]

theorem marginal {μ : PMF (Exit α)} {ν : Exit α → PMF (Exit β)} :
    (sequence μ ν).map Exit.value = μ.bind (fun x => (ν x).map Exit.value) := by
  simp only [sequence, PMF.map_bind, PMF.map_comp]
  rfl

end CVPRelease.Flow
