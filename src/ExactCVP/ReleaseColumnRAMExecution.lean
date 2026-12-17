import ExactCVP.ReleaseColumnRAMPhase

/-!
# Deterministic executions at arbitrary placement

The certificate binds the exact memory trace, write journal, elapsed
time and instruction count to the same pair of host states. No constraint
on incoming time, peak, or the rest of the host is used.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open LinftySVP.Algorithm (WellFormed space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {W : Window} {P : Program} {x y z : State} {u : Memory} {b t : Text}
  {i k j : ℕ} {E F : Finset ℕ}

/-- The actual code, entry and exit PCs, and every legal price ceiling. -/
structure Execution (W : Window) (P : Program) (x z : State) (t : Text)
    (k : ℕ) (E : Finset ℕ) : Prop where
  start : x.halted = false
  here : At P x.pc (fragment ctl (lowered t) x.pc)
  trace : Trace W t x.mem z.mem k E
  pc : z.pc = x.pc + (lowered t).size
  live : z.halted = false
  span : ∀ limit, x.pc + (lowered t).size ≤ limit → Span W limit P x z k

theorem Trace.placed (path : Trace W t x.mem u k E)
    (live : x.halted = false) (here : At P x.pc (fragment ctl (lowered t) x.pc)) :
    ∃ z, z.mem = u ∧ Execution W P x z t k E := by
  obtain ⟨z, mem, pc, active, host⟩ := path.steps x rfl
  exact ⟨z, mem, live, here, mem.symm ▸ path, pc, active live, host P live here⟩

namespace Execution

variable (h : Execution W P x y t k E)
include h

theorem enlarge (sub : E ⊆ F) : Execution W P x y t k F :=
  ⟨h.start, h.here, h.trace.enlarge sub, h.pc, h.live, h.span⟩

theorem seq (g : Execution W P y z b j E)
    (here : At P x.pc (fragment ctl (lowered (.seq t b)) x.pc)) :
    Execution W P x z (.seq t b) (k+j) E := by
  refine ⟨h.start, here, h.trace.seq g.trace, ?_, g.live, ?_⟩
  · rw [g.pc, h.pc]
    exact Nat.add_assoc ..
  · intro limit hl
    change x.pc + ((lowered t).size + (lowered b).size) ≤ limit at hl
    exact (h.span limit (by omega)).join (g.span limit (by rw [h.pc]; omega))

theorem law : run P k x = PMF.pure y := (h.span _ le_rfl).run

theorem member : y ∈ (run P k x).support := by rw [h.law]; simp

theorem resume (fuel : ℕ) : run P (k+fuel) x = run P fuel y := by
  rw [run_add, h.law, PMF.pure_bind]

theorem writes : WritePrefix P x k E := h.trace.writes P x rfl h.start h.here

theorem frame : SameOutside E x.mem y.mem := h.trace.frame

theorem frame_at (hi : i ≤ k) (hz : z ∈ (run P i x).support) : SameOutside E x.mem z.mem :=
  h.writes.frame i hi z hz

theorem records :
    ∃ es : List DenomRAM.Effect, es.length = k ∧ DenomRAM.Records P x es ∧
      ∀ e ∈ es, DenomRAM.Small (writeWidth W) e := by
  obtain ⟨es, len, log, small⟩ := h.trace.log
  exact ⟨es, len, log P x rfl h.start h.here, small⟩

/-- Each prefix clock is the sum of the actual fetched instruction costs. -/
theorem bill : DenomRAM.Billed P x y k := by
  obtain ⟨es, len, log, _⟩ := h.records
  rw [← len]
  exact log.billed (by rw [len]; exact h.law)

theorem pure_at (hi : i ≤ k) : ∃ z, run P i x = PMF.pure z := by
  obtain ⟨_, len, log, _⟩ := h.records
  exact log.pure_at (by omega)

theorem words (hi : i ≤ k) (hz : z ∈ (run P i x).support) (a : ℕ) :
    z.mem a = x.mem a ∨ bits (z.mem a) ≤ writeWidth W := by
  obtain ⟨_, len, log, small⟩ := h.records
  exact log.word_at small (by omega) hz a

theorem time : y.time ≤ x.time + W.unit (x.pc + (lowered t).size) * k :=
  (h.span _ le_rfl).time

theorem prefix_mono (hi : i ≤ k) (hz : z ∈ (run P i x).support) :
    z.halted = false ∧ z.time ≤ y.time ∧ z.peak ≤ y.peak := by
  obtain ⟨a, ha, later⟩ := LinftySVP.Algorithm.run_support_extend P x z hi hz
  rw [h.law, PMF.mem_support_pure_iff] at ha
  subst a
  refine ⟨?_, FasterSVP.RAM.run_mono _ _ _ _ later⟩
  cases stop : z.halted with
  | false => rfl
  | true =>
    rw [LinftySVP.Algorithm.run_halted _ _ _ stop, PMF.mem_support_pure_iff] at later
    exact (Bool.false_ne_true (h.live.symm.trans (later ▸ stop))).elim

/-- Count only possible updates, without bounding untouched words.
This relative peak estimate also works for unnormalized incoming peaks. -/
theorem sparse_peak (cap : ∀ a ∈ E, a ≤ W.hi) (hi : i ≤ k) (hz : z ∈ (run P i x).support) :
    z.peak ≤ max x.peak (space x.mem + E.card * (addressBits W.hi + writeWidth W + 1)) := by
  induction i generalizing z with
  | zero =>
    obtain rfl : z = x := (PMF.mem_support_pure_iff _ _).mp hz
    exact le_max_left ..
  | succ i ih =>
    have sp := DenomRAM.space_frame (h.frame_at hi hz) cap (h.words hi hz)
    rw [run_add] at hz
    obtain ⟨a, ha, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    rw [LinftySVP.Algorithm.run_one] at hz
    exact (DenomRAM.step_peak hz).trans
      (max_le (ih (Nat.le_of_succ_le hi) ha) (sp.trans (le_max_right ..)))

end Execution

theorem transpose_placed {p m n w : ℕ} {X : Split.IntTable m n} {rhs : Fin m → ℤ}
    (high : 257 < p) (src : Source p X rhs x.mem)
    (matrix : Edge.FitsTable w X) (target : Edge.Fits w rhs)
    (live : x.halted = false) (here : At P x.pc (transposeCode x.pc)) :
    let l := m*n+m
    let q := p+l
    let V := cacheWindow p m n w
    ∃ y, Execution V P x y transposeText (transposeTicks m n) (transposeWrites q l) ∧
      Cached p q X rhs y.mem ∧ run P (transposeTicks m n) x = PMF.pure y ∧
      y.pc = x.pc+33 ∧ y.halted = false ∧
      y.time ≤ x.time + V.unit (x.pc+33) * (12*(m*n)+8*m+15) ∧
      ∀ fuel, run P (transposeTicks m n+fuel) x = run P fuel y := by
  obtain ⟨_, path, out⟩ := transpose_trace (cache_layout high m n w) src
    (fun i j => (matrix i j).trans (le_max_left ..)) (fun i => (target i).trans (le_max_left ..))
  obtain ⟨y, mem, exec⟩ := path.placed live here
  exact ⟨y, exec, mem.symm ▸ out, exec.law, exec.pc, exec.live,
    by rw [← transpose_ticks]; exact exec.time, exec.resume⟩

#print axioms Execution.bill
#print axioms Execution.words
#print axioms Execution.sparse_peak
#print axioms transpose_placed
end CVPRelease.ColumnRAM
