import ExactCVP.ReleaseWriterField

/-!
# Calling the writer

`writer_runs` uses a caller-supplied window and a bound `k` on the input
width. `writer_runs_of_bound` supplies the accounting width itself. Neither
the code nor the output interval depends on that choice. `writer_placed`
exposes the deterministic breakpoint in the original caller's program.
-/

namespace CVPRelease.Writer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPBase.Encoding

variable {w : Window} {m : Memory} {z : ℤ} {q k : ℕ}
  {P : Program} {s u : State}

theorem writer_size : (lowered writer).size = 35 := rfl

theorem ticks_mono {a b : ℕ} (h : a ≤ b) : ticks a ≤ ticks b := by
  unfold ticks
  omega

theorem field_fits (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits z ≤ k) :
    q + (Signed.ofInt z).wire.length ≤ w.hi := by
  rw [field_length]
  omega

/-- Direct library judgment at the exact field length and step count. -/
theorem writer_runs_exact
    (input : m 200 = z) (cursor : m 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + (Signed.ofInt z).wire.length ≤ w.hi)
    (word : bits z ≤ (w.env 0).width) :
    Runs w writer m (ticks (bits z)) (writes q (Signed.ofInt z).wire.length) (Result m z q) := by
  obtain ⟨u, path, value⟩ := writer_trace input cursor lo capacity word
  exact ⟨u, _, path.steps, le_rfl, value, path.frame, path.writes⟩

/-- Bounded caller interface. The word condition concerns only register 200.
The capacity bound can overestimate the field length without weakening the frame. -/
theorem writer_runs
    (input : m 200 = z) (cursor : m 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits z ≤ k)
    (word : bits z ≤ (w.env 0).width) :
    Runs w writer m (ticks k) (writes q (Signed.ofInt z).wire.length) (Result m z q) :=
  (writer_runs_exact input cursor lo (field_fits capacity bound) word).mono
    (Finset.Subset.refl _) (ticks_mono bound) (fun _ _ h => h)

/-- The usual sufficient word budget `k ≤ w.width`. -/
theorem writer_runs_width
    (input : m 200 = z) (cursor : m 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits z ≤ k) (width : k ≤ w.width) :
    Runs w writer m (20*(k+1)) (writes q (Signed.ofInt z).wire.length) (Result m z q) :=
  (writer_runs input cursor lo capacity bound (data_word (bound.trans width))).mono
    (Finset.Subset.refl _) (ticks_linear k) (fun _ _ h => h)

/-- Budget enough data bits when the caller has specified only a buffer
capacity. The two address endpoints and all memory remain unchanged. -/
def fieldWindow (w : Window) (k : ℕ) : Window := {w with width := max w.width k}

/-- No separate width assumption is needed if the operand budget is chosen
from the given bound. This is the same path on the same physical RAM. -/
theorem writer_runs_of_bound
    (input : m 200 = z) (cursor : m 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits z ≤ k) :
    Runs (fieldWindow w k) writer m (ticks k)
      (writes q (Signed.ofInt z).wire.length) (Result m z q) :=
  writer_runs input cursor lo capacity bound (data_word (bound.trans (le_max_right ..)))

/-- All observations at the return point of one placed call. The limit
`L` for pricing code addresses is quantified after the return state. -/
structure Placed (w : Window) (P : Program) (s u : State) (z : ℤ) (q : ℕ) : Prop where
  pc : u.pc = s.pc + (lowered writer).size
  live : u.halted = false
  value : Result s.mem z q u.mem
  frame : SameOutside (writes q (Signed.ofInt z).wire.length) s.mem u.mem
  targets : WritePrefix P s (ticks (bits z)) (writes q (Signed.ofInt z).wire.length)
  span : ∀ L, s.pc + (lowered writer).size ≤ L → Span w L P s u (ticks (bits z))

/-- No restriction on the program before or after this copy of the writer. -/
theorem writer_placed
    (input : s.mem 200 = z) (cursor : s.mem 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + (Signed.ofInt z).wire.length ≤ w.hi)
    (word : bits z ≤ (w.env 0).width) (live : s.halted = false)
    (atCode : At P s.pc (fragment ctl (lowered writer) s.pc)) :
    ∃ u, Placed w P s u z q := by
  obtain ⟨v, path, result⟩ := writer_trace input cursor lo capacity word
  obtain ⟨u, mem, pc, running, price⟩ := path.steps s rfl
  subst v
  exact ⟨u, pc, running live, result, path.frame, path.writes P s rfl live atCode,
    price P live atCode⟩

namespace Placed

theorem run_eq (h : Placed w P s u z q) : run P (ticks (bits z)) s = PMF.pure u :=
  (h.span _ le_rfl).run

/-- Arbitrary continuation, including random or halting caller text. The
caller receives all unused fuel even if its width estimate was loose. -/
theorem resume (h : Placed w P s u z q) {fuel : ℕ} (enough : ticks (bits z) ≤ fuel) :
    run P fuel s = run P (fuel - ticks (bits z)) u := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, run_add, h.run_eq, PMF.pure_bind]

/-- Every supported intermediate memory already respects the same frame. -/
theorem frame_at (h : Placed w P s u z q) {j : ℕ} (hj : j ≤ ticks (bits z))
    {v : State} (hv : v ∈ (run P j s).support) :
    SameOutside (writes q (Signed.ofInt z).wire.length) s.mem v.mem :=
  h.targets.frame j hj v hv

/-- Actual log-cost time with the caller's code-address bound. -/
theorem time (h : Placed w P s u z q) {L : ℕ}
    (limit : s.pc + (lowered writer).size ≤ L) (bound : bits z ≤ k) :
    u.time ≤ s.time + w.unit L * ticks k :=
  (h.span L limit).time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ticks_mono bound)) _)

/-- The relative peak bound includes any live storage the caller brought
to the call. Well-formedness only relates that storage to its recorded peak. -/
theorem peak (h : Placed w P s u z q) {L : ℕ}
    (limit : s.pc + (lowered writer).size ≤ L) (bound : bits z ≤ k) (wf : WellFormed s) :
    u.peak ≤ s.peak + 2 * (w.unit L * ticks k) := by
  have elapsed := h.time limit bound
  have supported : u ∈ (run P (ticks (bits z)) s).support := by rw [h.run_eq]; simp
  have upper := peak_le_initial_plus_twice_elapsed P _ s u wf supported
  omega

end Placed

end CVPRelease.Writer

#print axioms CVPRelease.Writer.writer_runs
#print axioms CVPRelease.Writer.writer_runs_of_bound
#print axioms CVPRelease.Writer.writer_placed
#print axioms CVPRelease.Writer.Placed.resume
#print axioms CVPRelease.Writer.Placed.peak
