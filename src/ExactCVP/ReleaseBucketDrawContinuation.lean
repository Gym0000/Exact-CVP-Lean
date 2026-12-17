import ExactCVP.ReleaseBucketDrawLaw

/-! # Sequential use with arbitrary caller histories -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

variable {α : Type} {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
    {B u n : ℕ} {prior : PMF (Flow.Exit α)}

/-- Keep the complete previous exit in the joint law. The quota, row
pointer, free pointer and placement may all depend on that exit. The draw is
independent of the prior exit. Outgoing counters can depend on the draw. -/
theorem draw_after (first : Flow.Segment P s B prior) (pos : 0 < u)
    (Q b p : Flow.Exit α → ℕ)
    (ready : ∀ x ∈ prior.support, 257 < p x ∧ Entry x.state.mem u n (Q x) (b x) (p x) ∧
      x.state.halted = false ∧ At P x.state.pc (image code x.state.pc)) :
    ∃ f : Flow.Exit α → Sample u n → LinftySVP.Algorithm.State,
      let μ := Truncate.uniform (Sample u n)
      let joint := fresh prior μ f (ticks u n)
      Flow.Segment P s (B+ticks u n) joint ∧
      joint.map (fun y => (y.value.1, readDesc u n y.state)) = independent prior μ ∧
      (∀ x ∈ prior.support, ∀ φ, Returned x.state u n (Q x) (b x) (p x) φ (f x φ)) ∧
      (∀ x ∈ prior.support, PrefixSafe P x.state (ticks u n)
        (cost u n (Q x) (p x) P.length) (writes u n (p x))) ∧
      ∀ N ≥ B+ticks u n, run P N s = prior.bind fun x =>
        μ.bind fun φ => run P (N-(x.ticks+ticks u n)) (f x φ) := by
  have runAt (x) (hx : x ∈ prior.support) :=
    draw_segment (ready x hx).1 pos (ready x hx).2.1 (ready x hx).2.2.1 (ready x hx).2.2.2
  let _ : Nonempty LinftySVP.Algorithm.State := ⟨s⟩
  choose! f calls segs obs result tail using runAt
  have seg := fresh_segment first (fun x hx => (calls x hx).law)
  refine ⟨f, seg, ?_, result, ?_, fun _ hn => fresh_resume seg hn⟩
  · have obsLaw := fresh_observe (prior := prior) (finish := f)
      (ν := Truncate.uniform (Sample u n)) (ticks u n) id (fun _ => readDesc u n)
      (fun x hx φ => (result x hx φ).viaPointers)
    rw [PMF.map_id] at obsLaw
    exact obsLaw
  · intro x hx i hi y hy
    obtain ⟨live, fr, time, peak, storage⟩ := (calls x hx).prefix_resources i hi y hy
    have le := charge_le (n := n) (Q := Q x) (C := P.length) pos (ready x hx).1
    exact ⟨live, fr, by omega, by omega, by omega⟩

/-- Use the physical observation as the argument of a subsequent decision
kernel. The identity does not impose any restriction on the kernel. -/
theorem bind_read {Q b p : ℕ} (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc))
    (next : Sample u n → PMF α) :
    ((run P (ticks u n) s).bind fun y => next (readDesc u n y)) =
      (Truncate.uniform (Sample u n)).bind next := by
  obtain ⟨_, _, path⟩ := physical_run (w := win u n Q p high) ⟨high, le_rfl, le_rfl⟩
    pos e live placed
  rw [← path.descriptor_marginal, PMF.bind_map]
  rfl

#print axioms draw_after
#print axioms bind_read

end CVPRelease.BucketDraw
