import ExactCVP.ReleaseOutStreamRuns

/-!
# Returning at any program counter

The price limit can be chosen after the path. The same witness gives the
exact fuel split, the log-cost time bound and protection of the caller's
memory at every supported intermediate state.
-/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- Resolve all branch targets at the caller's address. No halt is appended. -/
def code (t : Text) (pc : ℕ) : Program := fragment ctl (lowered t) pc

theorem code_length (t : Text) (pc : ℕ) : (code t pc).length = (lowered t).size :=
  fragment_length ..

/-- The cost can also be recovered from the output count and field count.
This identity is for accounting after the run. -/
theorem cost_eq (reply : Bool) (xs : List ℤ) :
    2 * cost reply xs = 22 + 6 * (lead reply).length + 22 * xs.length + 15 * (encode xs).length := by
  unfold cost
  induction xs with
  | nil =>
    rw [loopCost, List.length_nil, show (encode []).length = 0 from rfl]
    omega
  | cons z zs ih =>
    rw [length_cons, Writer.field_length, List.length_cons, loopCost, Writer.ticks]
    omega

/-- A log-cost time allowance in the actual model. -/
def time (w : Window) (L : ℕ) (reply : Bool) (n k : ℕ) : ℕ :=
  w.unit L * ticks reply n k

theorem time_poly (w : Window) (L : ℕ) (reply : Bool) (n k : ℕ) :
    time w L reply n k ≤
      (1 + 3 * addressBits (max w.hi L) + (w.width + addressBits (max w.hi L) + 3)^2) *
        (14 + 26 * (n * (k+1))) :=
  Nat.mul_le_mul_left (w.unit L) (ticks_linear reply n k)

/-- All fields refer to the same live return state and the same actual path. -/
structure Placed (w : Window) (H : Program) (s u : State) (t : Text)
    (p : ℕ) (bs : List Bool) (j : ℕ) : Prop where
  pc : u.pc = s.pc + (lowered t).size
  live : u.halted = false
  result : Result s.mem p bs u.mem
  targets : WritePrefix H s j (writes p (1+bs.length))
  span : ∀ L, s.pc + (lowered t).size ≤ L → Span w L H s u j

variable {w : Window} {H : Program} {s u : State} {t : Text} {a p j k L : ℕ}
  {reply : Bool} {xs : List ℤ} {bs : List Bool}

/-- A deterministic breakpoint for either version, with all loop registers exposed. -/
theorem encoder_placed (layout : Layout w reply a p xs.length k)
    (input : Input s.mem a p xs) (wide : Widths xs k) (width : k ≤ w.width)
    (live : s.halted = false) (here : At H s.pc (code (encoder reply) s.pc)) :
    ∃ u, Placed w H s u (encoder reply) p (message reply xs) (cost reply xs) ∧
      Stopped (a+xs.length) u.mem ∧ Input u.mem a p xs := by
  obtain ⟨v, path, out⟩ := encoder_trace layout input wide width
  obtain ⟨u, mem, pc, running, price⟩ := path.steps s rfl
  subst v
  exact ⟨u, ⟨pc, running live, out.toResult, path.writes H s rfl live here, price H live here⟩,
    out.toStopped, out.toResult.input_of_layout layout wide input⟩

theorem stream_placed (layout : Layout w false a p xs.length k)
    (input : Input s.mem a p xs) (wide : Widths xs k) (width : k ≤ w.width)
    (live : s.halted = false) (here : At H s.pc (code stream s.pc)) :
    ∃ u, Placed w H s u stream p (encode xs) (cost false xs) ∧
      Stopped (a+xs.length) u.mem ∧ Input u.mem a p xs :=
  encoder_placed layout input wide width live here

theorem answer_placed {n : ℕ} (x : Spec.Coeff n) (layout : Layout w true a p n k)
    (base : s.mem 202 = (a : ℤ)) (count : s.mem 203 = (n : ℤ)) (dest : s.mem 204 = (p : ℤ))
    (src : ∀ i, s.mem (a+i.val) = x i) (wide : ∀ i, bits (x i) ≤ k) (width : k ≤ w.width)
    (live : s.halted = false) (here : At H s.pc (code answer s.pc)) :
    ∃ u, Placed w H s u answer p (Spec.answer x) (cost true (List.ofFn x)) ∧
      Stopped (a+n) u.mem ∧ Input u.mem a p (List.ofFn x) := by
  have h := encoder_placed (xs := List.ofFn x) (reply := true) (a := a) (p := p)
    (w := w) (k := k) (by rwa [List.length_ofFn]) (input_ofFn base count dest src)
    (widths_ofFn wide) width live here
  rw [List.length_ofFn] at h
  exact h

theorem failure_placed (lo : 257 < p) (hi : p+2 ≤ w.hi) (dest : s.mem 204 = (p : ℤ))
    (live : s.halted = false) (here : At H s.pc (code failure s.pc)) :
    ∃ u, Placed w H s u failure p [false] 5 ∧
      WritePrefix H s 5 {201,208,p,p+1} ∧ u.mem ctl = s.mem ctl := by
  obtain ⟨v, path, out⟩ := failure_trace lo hi dest
  obtain ⟨u, mem, pc, running, price⟩ := path.steps s rfl
  subst v
  have sub : ({201,208,p,p+1} : Finset ℕ) ⊆ writes p 2 := by
    intro i h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rw [mem_writes, mem_scratch]
    omega
  have pre := path.writes H s rfl live here
  refine ⟨u, ⟨pc, running live, out, writePrefix_mono pre sub, price H live here⟩,
    pre, path.frame _ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl]
  omega

namespace Placed

theorem run_eq (h : Placed w H s u t p bs j) : run H j s = PMF.pure u :=
  (h.span _ le_rfl).run

theorem member (h : Placed w H s u t p bs j) : u ∈ (run H j s).support := by
  rw [h.run_eq]
  simp

theorem well (h : Placed w H s u t p bs j) (wf : WellFormed s) : WellFormed u :=
  Verdict.run_wellFormed H j wf h.member

/-- Pass every unused instruction to the continuation, even under a loose budget. -/
theorem resume (h : Placed w H s u t p bs j) {fuel : ℕ} (enough : j ≤ fuel) :
    run H fuel s = run H (fuel-j) u := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, run_add, h.run_eq, PMF.pure_bind]

theorem frame_at (h : Placed w H s u t p bs j) {i : ℕ} (hi : i ≤ j)
    {v : State} (hv : v ∈ (run H i s).support) :
    SameOutside (writes p (1+bs.length)) s.mem v.mem :=
  h.targets.frame i hi v hv

theorem time_bound (h : Placed w H s u t p bs j) (limit : s.pc+(lowered t).size ≤ L)
    {B : ℕ} (hj : j ≤ B) : u.time ≤ s.time + w.unit L * B :=
  (h.span L limit).time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _)

theorem peak_bound (h : Placed w H s u t p bs j) (limit : s.pc+(lowered t).size ≤ L)
    {B : ℕ} (hj : j ≤ B) (wf : WellFormed s) : u.peak ≤ s.peak + 2 * (w.unit L * B) := by
  have := h.time_bound limit hj
  have := peak_le_initial_plus_twice_elapsed H j s u wf h.member
  omega

theorem bounds (h : Placed w H s u t p bs (cost reply xs))
    (limit : s.pc+(lowered t).size ≤ L) (wide : Widths xs k) (wf : WellFormed s) :
    u.time ≤ s.time + time w L reply xs.length k ∧
    u.peak ≤ s.peak + 2 * time w L reply xs.length k :=
  ⟨h.time_bound limit (wide.cost_le reply), h.peak_bound limit (wide.cost_le reply) wf⟩

/-- Any deterministic prologue can precede a path-dependent random continuation. -/
theorem prepend (h : Placed w H s u t p bs j) {α : Type} {B : ℕ} {μ : PMF (Flow.Exit α)}
    (suffix : Flow.Segment H u B μ) :
    Flow.Segment H s (j+B) (μ.map (Flow.Exit.after j)) :=
  suffix.prepend h.run_eq

end Placed
end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.code
#print axioms CVPRelease.OutStream.cost_eq
#print axioms CVPRelease.OutStream.encoder_placed
#print axioms CVPRelease.OutStream.stream_placed
#print axioms CVPRelease.OutStream.answer_placed
#print axioms CVPRelease.OutStream.failure_placed
#print axioms CVPRelease.OutStream.Placed.frame_at
#print axioms CVPRelease.OutStream.Placed.resume
#print axioms CVPRelease.OutStream.Placed.bounds
#print axioms CVPRelease.OutStream.time_poly
