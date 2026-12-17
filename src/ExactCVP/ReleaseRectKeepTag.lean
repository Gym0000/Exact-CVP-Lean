import ExactCVP.ReleaseRectKeepCaller

/-!
# Carrying a physical flag through a deterministic continuation

A law on triples alone would identify an actual winner at the origin
with the fallback. Retain the full incoming exit temporarily as a proof
label, so the deterministic postprocessor can also export the flag law.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

open Adaptive (Charge Move)

variable {α β : Type} {H : Program} {s : State} {b : ℕ}
  {μ : PMF (Exit α)} {cap : Charge} {E : Finset ℕ}

def remember (x : Exit α) : Exit (Exit α) := ⟨x, x.state, x.ticks⟩

theorem remember_segment (seg : Segment H s b μ) :
    Segment H s b (μ.map remember) := by
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact seg.bounded x hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact seg.physical x hx
  · intro N hn
    rw [PMF.bind_map]
    exact seg.resume _ hn

/-- A deterministic final move from each breakpoint, with the joint law
of the flag and result and a trace back to that exact breakpoint. -/
theorem tagged_move (seg : Segment H s b μ) (f : α → β)
    (flag : Exit α → ℤ) (post : Exit α → State → Charge → Prop)
    (step : ∀ x ∈ μ.support, ∃ u d, Move H E cap x.state u d ∧ post x u d)
    (reads : ∀ x u d, post x u d → u.mem 141 = flag x) :
    ∃ ν : PMF (Exit β), Segment H s (b+cap.ticks) ν ∧
      ν.map Exit.value = (μ.map Exit.value).map f ∧
      ν.map (fun y => (y.state.mem 141, y.value)) = μ.map (fun x => (flag x, f x.value)) ∧
      ∀ y ∈ ν.support, ∃ x ∈ μ.support, ∃ d, Move H E cap x.state y.state d ∧
        post x y.state d ∧ y.ticks = x.ticks + d.ticks ∧ y.value = f x.value := by
  have act (y) (hy : y ∈ (μ.map remember).support) :
      ∃ u d, Move H E cap y.state u d ∧ post y.value u d := by
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact step _ hx
  obtain ⟨ν, path, law, trace⟩ := Flow.postprocess (remember_segment seg)
    (fun x => (flag x, f x.value)) (fun y => post y.value) act
  rw [PMF.map_comp, PMF.map_comp] at law
  have info (v) (hv : v ∈ ν.support) :
      ∃ x ∈ μ.support, ∃ d, Move H E cap x.state v.state d ∧ post x v.state d ∧
        v.ticks = x.ticks + d.ticks ∧ v.value = (flag x, f x.value) := by
    obtain ⟨y, hy, d, move, out, ticks, val⟩ := trace v hv
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨x, hx, d, move, out, ticks, val⟩
  refine ⟨_, path.map Prod.snd, ?_, ?_, ?_⟩
  · have joint := congrArg (fun ρ => PMF.map Prod.snd ρ) law
    rw [PMF.map_comp, PMF.map_comp] at joint ⊢
    exact joint
  · rw [PMF.map_comp, ← show ν.map Exit.value = μ.map (fun x => (flag x, f x.value)) from law]
    apply Repeat.map_on
    intro v hv
    obtain ⟨x, _, d, _, out, _, val⟩ := info _ hv
    change (v.state.mem 141, v.value.2) = v.value
    rw [reads _ _ _ out, val]
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨x, hx, d, move, out, ticks, val⟩ := info _ hv
    exact ⟨x, hx, d, move, out, ticks, congrArg Prod.snd val⟩

#print axioms tagged_move

end CVPRelease.RectKeep

