import ExactCVP.ReleaseRectKeepRestore

/-!
# One joint law for the full placed computation

The map on guest exits preserves their weights and values. Only the
machine state and actual elapsed ticks change. Its state component must
be witnessed by a physical deterministic run for *each* supported exit.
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

open LinftySVP.Algorithm (run_add)

section
variable {α : Type} {H : Program} {s t : State} {b : ℕ} {μ : PMF (Exit α)}

def finish (pre post : ℕ) (f : Exit α → State) (x : Exit α) : Exit α :=
  ⟨x.value, f x, pre+(x.ticks+post)⟩

theorem wrap_segment {pre post : ℕ} (first : run H pre s = PMF.pure t)
    (body : Segment H t b μ) (f : Exit α → State)
    (last : ∀ x ∈ μ.support, run H post x.state = PMF.pure (f x)) :
    Segment H s (pre+(b+post)) (μ.map (finish pre post f)) := by
  let tail := fun x : Exit α => Exit.mk x.value (f x) (x.ticks+post)
  have seg : Segment H t (b+post) (μ.map tail) := by
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact Nat.add_le_add_right (body.bounded x hx) _
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      change f x ∈ (run H (x.ticks+post) t).support
      rw [run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨_, body.physical x hx, by
        rw [last x hx, PMF.mem_support_pure_iff]⟩
    · intro N enough
      rw [body.resume N (by omega), PMF.bind_map]
      apply Flow.bind_on
      intro x hx
      change run H (N-x.ticks) x.state = run H (N-(x.ticks+post)) (f x)
      have le := body.bounded x hx
      rw [show N-x.ticks = post+(N-(x.ticks+post)) by omega, run_add, last x hx, PMF.pure_bind]
  have placed := seg.prepend first
  rw [PMF.map_comp] at placed
  exact placed
end

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}

/-- The original search distribution, with the decoded row joined to its own triple. -/
noncomputable def law (Z : Program) (T : ℕ → ℕ) (C : Twice.Cleared d n)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) :=
  (((R.input C h).search (Nat.two_pow_pos (exponent n))).law Z T).map (RecoverRows.answer R h)

def ticks (plan : Schedule) (K : ℕ) (p : Bank) (n a b c d v pc len : ℕ) :=
  200 + (RectSetup.totalTicks plan K (shifted p) n a b c d v (pc+200) len + 207)

abbrev GuestRun (H Z : Program) (T : ℕ → ℕ) (plan : Schedule) (K : ℕ)
    (p : Bank) (C : Twice.Cleared d n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (t : State) (μ : PMF (Exit (Answer a b c n))) :=
  RectSetup.Complete H Z T plan K (shifted p) C D R h t μ

/-- The retained map pairs every supported intermediate state with its own reload.
The segment's resume equation works for any continuation in the same host. -/
structure Complete (H Z : Program) (T : ℕ → ℕ) (plan : Schedule) (K : ℕ)
    (p : Bank) (C : Twice.Cleared d n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (s : State)
    (ν : PMF (Exit (Answer a b c n))) : Prop where
  physical : Segment H s (ticks plan K p n a b c d (rowWidth C R h) s.pc Z.length) ν
  joint : ν.map Exit.value = law Z T C R h
  traced : ∃ t μ f, Entry H p C D R h s t ∧ GuestRun H Z T plan K p C D R h t μ ∧
    (∀ x ∈ μ.support, Restore H p.free c s.mem x.state (f x)) ∧ ν = μ.map (finish 200 207 f)

theorem wrap (entry : Entry H p C D R h s t)
    (body : GuestRun H Z T plan K p C D R h t μ)
    (site : Guest.Placed H (t.pc+(RectSetup.program t.pc Z).length) leaveCode) :
    ∃ ν, Complete H Z T plan K p C D R h s ν := by
  obtain ⟨f, placed⟩ := Adaptive.select_on μ
    (fun x z => Restore H p.free c s.mem x.state z)
    (fun x hx => restore entry (body.result x hx) site)
  have seg := wrap_segment entry.path.run_eq body.physical f
    (fun x hx => (placed x hx).path.run_eq)
  rw [entry.path.pc] at seg
  refine ⟨_, seg, ?_, t, μ, f, entry, body, placed, rfl⟩
  rw [PMF.map_comp]
  exact body.joint

/-- A call from the unshifted raw ports, in any host containing this image. -/
theorem execute (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (r : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (site : Guest.Placed H s.pc (program s.pc Z)) :
    ∃ ν, Complete H Z T plan K p C D R h s ν := by
  obtain ⟨t, entry, here, next⟩ := handoff r live site
  obtain ⟨μ, body⟩ := RectSetup.execute fit calls rate entry.ready entry.path.live
    (entry.path.well well) here
  exact wrap entry body next

/-- View a final exit in terms of the very same setup/search/recovery run.
The guest duration varies with the outcome. -/
theorem Complete.route (e : Complete H Z T plan K p C D R h s ν)
    (y) (hy : y ∈ ν.support) :
    ∃ t μ x, Entry H p C D R h s t ∧ GuestRun H Z T plan K p C D R h t μ ∧
      x ∈ μ.support ∧ Restore H p.free c s.mem x.state y.state ∧
      y.value = x.value ∧ y.ticks = 200+(x.ticks+207) := by
  obtain ⟨t, μ, f, entry, body, last, rfl⟩ := e.traced
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact ⟨t, μ, x, entry, body, hx, last x hx, rfl, rfl⟩

#print axioms ticks
#print axioms wrap_segment
#print axioms wrap
#print axioms execute
#print axioms Complete.route

end CVPRelease.RectKeep

