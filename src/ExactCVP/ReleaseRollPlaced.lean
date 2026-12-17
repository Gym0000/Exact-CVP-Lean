import ExactCVP.ReleaseRollRun

/-!
# Physical placement and costs

The fragment may start at any program counter. The exact fuel breakpoint
is independent of the tape. The time estimate uses the price for the
caller's entire image and the actual operand envelope.
-/

namespace CVPRelease.Roll

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI

/-- No extra memory beyond the source is needed. -/
def tightWindow (src s t : ℕ) (high : 257 < src) : Window :=
  ⟨src, src + (s + t), max s t, high⟩

theorem tight_bounds (src s t : ℕ) (high : 257 < src) :
    Bounds (tightWindow src s t high) src s t :=
  Bounds.of_width high le_rfl le_rfl

def charge (w : Window) (L n : ℕ) : ℕ := w.unit L * ticks n

theorem charge_le (w : Window) (L s t : ℕ) :
    charge w L (s + t) ≤
      (1 + 3 * addressBits (max w.hi L) + ((w.env L).width + 1)^2) * (22 * (s + t + 1)) :=
  Nat.mul_le_mul_left _ (ticks_le _)

/-- Concrete return, with the actual instruction, time and write certificates. -/
structure Returned (w : Window) (L : ℕ) (P : Program) (q c : ℚ) (p src : ℕ)
    (x : Scalar.Tape (blockSize q c p)) (s z : State) : Prop where
  pc : z.pc = s.pc + 38
  live : z.halted = false
  output : OutputAt s.mem z.mem q c p src x
  frame : SameOutside writes s.mem z.mem
  stores : WritePrefix P s (ticks (blockSize q c p)) writes
  span : Span w L P s z (ticks (blockSize q c p))

variable {w : Window} {P : Program} {L src p : ℕ} {q c : ℚ}
  {x : Scalar.Tape (blockSize q c p)} {s z : State}

theorem Returned.time (ret : Returned w L P q c p src x s z) :
    z.time ≤ s.time + charge w L (blockSize q c p) := ret.span.time

theorem Returned.peak (ret : Returned w L P q c p src x s z) (hw : WellFormed s) :
    z.peak ≤ s.peak + 2 * charge w L (blockSize q c p) := by
  have hz : z ∈ (run P (ticks (blockSize q c p)) s).support := by rw [ret.span.run]; simp
  have := peak_le_initial_plus_twice_elapsed P _ s z hw hz
  have := ret.time
  omega

theorem Returned.prefix_frame (ret : Returned w L P q c p src x s z)
    {j : ℕ} (hj : j ≤ ticks (blockSize q c p)) {v : State} (hv : v ∈ (run P j s).support) :
    SameOutside writes s.mem v.mem :=
  ret.stores.frame j hj v hv

/-- Even a caller observing an intermediate instruction retains the header
and every tagged cell, including cells after the attempted block. -/
theorem Returned.prefix_preserved (ret : Returned w L P q c p src x s z)
    {j : ℕ} (hj : j ≤ ticks (blockSize q c p)) {v : State} (hv : v ∈ (run P j s).support)
    (hdr : Header s.mem q c p) {b : ℕ} (high : 257 < b) {xs : List Bool}
    (tags : Pilot.B.Tagged s.mem b xs) :
    Preserved s.mem v.mem ∧ Header v.mem q c p ∧ Pilot.B.Tagged v.mem b xs := by
  have fr := ret.prefix_frame hj hv
  exact ⟨preserved_of_frame fr, header_of_frame fr hdr, tags_of_frame fr high tags⟩

theorem Returned.continue_run (ret : Returned w L P q c p src x s z) (extra : ℕ) :
    run P (ticks (blockSize q c p) + extra) s = run P extra z := by
  rw [run_add, ret.span.run, PMF.pure_bind]

/-- Caller-specified jump limit, with no constraint on the initial state
metadata other than liveness. -/
theorem roll_placed_at (bound : Bounds w src (indexSize q c p) (h p))
    (hdr : Header s.mem q c p) (base : s.mem 225 = (src : ℤ))
    (data : Pilot.B.Tagged s.mem src (List.ofFn x)) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered rollText) s.pc)) (limit : s.pc + 38 ≤ L) :
    ∃ z, Returned w L P q c p src x s z := by
  obtain ⟨u, steps, out, fr, pre⟩ := roll_exact bound hdr base data
  obtain ⟨z, mem, pc, running, atPc⟩ := steps s rfl
  exact ⟨z, pc, running live, mem.symm ▸ out, mem.symm ▸ fr, pre P s rfl live placed,
    atPc P live placed L limit⟩

theorem placement_limit {pc : ℕ} (placed : At P pc (fragment ctl (lowered rollText) pc)) :
    pc + 38 ≤ P.length := by
  have last : 37 < (fragment ctl (lowered rollText) pc).length := by
    rw [fragment_length, rollText_size]
    decide
  have atLast := placed 37 last
  rw [List.getElem?_eq_getElem last] at atLast
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atLast
  omega

/-- Placement alone suffices when charging against the whole image. -/
theorem roll_placed (bound : Bounds w src (indexSize q c p) (h p))
    (hdr : Header s.mem q c p) (base : s.mem 225 = (src : ℤ))
    (data : Pilot.B.Tagged s.mem src (List.ofFn x)) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered rollText) s.pc)) :
    ∃ z, Returned w P.length P q c p src x s z :=
  roll_placed_at bound hdr base data live placed (placement_limit placed)

end CVPRelease.Roll
