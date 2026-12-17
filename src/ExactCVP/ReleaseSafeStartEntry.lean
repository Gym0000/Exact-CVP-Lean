import ExactCVP.ReleaseSafeStartGate

/-!
# One host program, memory and clock from raw input to solver dispatch
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {m n L N j k : ℕ} {P : Program} {s x y z : State} {B : Basis m n}
  {t : Fin m → ℚ} {c : Schedule} {yes no : Text}

/-- Exact duration after the loader has returned. -/
def tailTicks (c : Schedule) (n N : ℕ) := moveTicks N + gateTicks c n

/-- Exact fuel from initialization to the first instruction of the selected arm. -/
def entryTicks (c : Schedule) (m n L : ℕ) :=
  loaderTicks L (Input.fieldCount m n) + tailTicks c n (Input.fieldCount m n)

/-- The gate writes strictly below every possible new table. -/
theorem gate_low {i : ℕ} (hi : i ∈ gateWrites) : i ≤ 256 := by
  simp only [gateWrites, publishWrites, Branch.writes, Finset.mem_union, mem_rg,
    Finset.mem_singleton] at hi
  omega

theorem move_below (L N : ℕ) : moveWrites L N ⊆ Finset.range (F₀ L N) := by
  intro i hi
  rw [mem_moveWrites] at hi
  have := (beyond L).1
  rw [Finset.mem_range]
  unfold F₀ at *
  omega

theorem gate_below (L N : ℕ) : gateWrites ⊆ Finset.range (F₀ L N) := by
  intro i hi
  have := (beyond L).1
  have := gate_low hi
  rw [Finset.mem_range, F₀]
  omega

/-- The two intermediate states are the *actual* return from the loader
and the completion of the last copy iteration, respectively. -/
structure Stages (P : Program) (s x y z : State) (c : Schedule) (B : Basis m n)
    (t : Fin m → ℚ) (yes no : Text) (j : ℕ) : Prop where
  loader : Input.Returned P s (cvpBits B t) [] (Input.fields B t) j x
  cut : Input.Returned (P.take (s.pc+88)) s (cvpBits B t) [] (Input.fields B t) j x
  clock : j = loaderTicks (cvpBits B t).length (Input.fields B t).length
  original : Input.Resident B t x.mem
  counters : Counters (cvpBits B t).length x.mem
  move : Segment (inputWindow c B t) (cvpBits B t).length (Input.fields B t).length
    (endPC s.pc yes no) P x y (moveTicks (Input.fields B t).length)
  moved : Moved B t y.mem
  pc : y.pc = s.pc+99
  dispatch : GateRun (endPC s.pc yes no) P y z c B t yes no

/-- The complete execution up to the handoff, at a possibly nonzero PC. -/
structure Entry (P : Program) (s z : State) (c : Schedule) (B : Basis m n)
    (t : Fin m → ℚ) (yes no : Text) (k : ℕ) : Prop where
  input : s.mem = loadBits (cvpBits B t)
  running : s.halted = false
  place : At P s.pc (code s.pc c yes no)
  stages : ∃ j x y, k = j + tailTicks c n (Input.fields B t).length ∧
    Stages P s x y z c B t yes no j

/-- Arbitrary placement with no initial scratch, width or clean-tail premise. -/
theorem entry_placed (B : Basis m n) (t : Fin m → ℚ) (schedule : 0 < n → 100000 ≤ c.q)
    (place : At P s.pc (code s.pc c yes no))
    (mem : s.mem = loadBits (cvpBits B t)) (live : s.halted = false) :
    ∃ k z, Entry P s z c B t yes no k := by
  have right := place.right
  rw [Input.code_length] at right
  obtain ⟨j, x, loaded, resident, words, cut, clock⟩ := loader_placed B t place.left mem live
  have atMove : At P x.pc (moveCode x.pc) := by rw [loaded.pc]; exact right.left
  obtain ⟨y, move, cursor, _, pc⟩ := move_placed (fits_input c B t) words loaded.words
    loaded.result.count (nonempty B t) loaded.live atMove
    (b := endPC s.pc yes no) (by rw [loaded.pc, endPC]; omega)
  have out : y.pc = s.pc+99 := by rw [pc, loaded.pc]
  have atGate : At P y.pc (fragment ctl (lowered (gate c yes no)) y.pc) := by
    have rest := right.right
    rw [move_length] at rest
    rw [out]
    exact rest
  obtain ⟨z, dispatch⟩ := gate_placed schedule cursor move.live atGate
    (b := endPC s.pc yes no) (by rw [out, gate_size, endPC]; omega)
  exact ⟨_, z, mem, live, place, j, x, y, rfl,
    loaded, cut, clock, resident, words, move, cursor, out, dispatch⟩

namespace Stages

variable (h : Stages P s x y z c B t yes no j)
include h

theorem span : Span (inputWindow c B t) (endPC s.pc yes no) P x z
    (tailTicks c n (Input.fields B t).length) := h.move.span.join h.dispatch.span

theorem tail_steps : tailTicks c n (Input.fields B t).length ≤ 10*(cvpBits B t).length+77 := by
  have := h.dispatch.ticks
  have := (Wire.cvpBits_dimension_sizes B t).2
  have := Input.fields_count_le B t
  rw [tailTicks, moveTicks, Input.fields_length]
  omega

theorem writes : WritePrefix P s (j + tailTicks c n (Input.fields B t).length)
    (Finset.range (free (cvpBits B t).length m n)) := by
  rw [← free_eq B t]
  apply writePrefix_append h.loader.law
  · apply writePrefix_mono h.loader.writes
    exact Finset.range_mono ((beyond _).2.trans (Nat.le_add_right ..))
  · exact writePrefix_append h.move.span.run (writePrefix_mono h.move.writes (move_below ..))
      (writePrefix_mono h.dispatch.writes (gate_below ..))

theorem tape : CVPBase.RAM.Relocate.Saved (cvpBits B t) y.mem :=
  h.move.tape h.original.saved le_rfl (by rw [h.move.span.run]; simp)

theorem table_in_gate {i : ℕ} (hi : i ≤ gateTicks c n) {v : State}
    (hv : v ∈ (run P i y).support) : WordsAt v.mem (a (cvpBits B t).length) (Input.fields B t) := by
  have fr := h.dispatch.writes.frame i hi v hv
  have := (beyond (cvpBits B t).length).1
  intro r
  refine (fr _ ?_).trans (h.moved.table r)
  intro bad
  have := gate_low bad
  omega

end Stages

namespace Entry

variable (h : Entry P s z c B t yes no k)
include h

theorem exact_ticks : k = entryTicks c m n (cvpBits B t).length := by
  obtain ⟨_, _, _, time, path⟩ := h.stages
  rw [time, path.clock, Input.fields_length]
  rfl

theorem law : run P k s = PMF.pure z := by
  obtain ⟨j, x, y, rfl, path⟩ := h.stages
  exact (path.loader.resume _).trans path.span.run

theorem resume (fuel : ℕ) : run P (k+fuel) s = run P fuel z := Input.continue_run h.law fuel

theorem live : z.halted = false := by
  obtain ⟨_, _, _, _, path⟩ := h.stages
  exact path.dispatch.control.1

theorem pc : z.pc = armPC s.pc no (Regime.main c n) := by
  obtain ⟨_, _, _, _, path⟩ := h.stages
  rw [path.dispatch.control.2.1, path.pc, armPC]

theorem here :
    At P z.pc (fragment ctl (lowered (if Regime.main c n then yes else no)) z.pc) := by
  obtain ⟨_, _, _, _, path⟩ := h.stages
  exact path.dispatch.control.2.2

theorem steps : k ≤ 30*(cvpBits B t).length + 114 := by
  obtain ⟨j, x, y, rfl, path⟩ := h.stages
  have := path.tail_steps
  have raw : j ≤ 20*(cvpBits B t).length+37 := path.loader.duration
  omega

theorem writes : WritePrefix P s k (Finset.range (free (cvpBits B t).length m n)) := by
  obtain ⟨_, _, _, rfl, path⟩ := h.stages
  exact path.writes

theorem frame : SameOutside (Finset.range (free (cvpBits B t).length m n)) s.mem z.mem :=
  h.writes.frame k le_rfl z (by rw [h.law]; simp)

/-- The zero bank comes from the public sparse support and the write
restrictions of all three stages. No cell at the endpoint is written. -/
theorem clean_at {i : ℕ} (hi : i ≤ k) {v : State} (hv : v ∈ (run P i s).support) :
    Guest.Clean (free (cvpBits B t).length m n) v.mem := by
  intro p hp
  rw [h.writes.frame i hi v hv p (by rw [Finset.mem_range]; omega), h.input]
  apply Finsupp.notMem_support_iff.mp
  intro bad
  have := Finset.mem_range.mp (LinftySVP.Algorithm.loadBits_support_subset _ bad)
  unfold free F₀ a at hp
  omega

theorem ready : Ready c B t z.mem := by
  obtain ⟨_, _, _, _, path⟩ := h.stages
  exact ⟨path.dispatch.post.1, path.dispatch.post.2, h.clean_at le_rfl (by rw [h.law]; simp)⟩

theorem well : WellFormed z := by
  obtain ⟨_, _, _, _, path⟩ := h.stages
  exact Input.run_wellFormed path.loader.well (by rw [path.span.run]; simp)

end Entry
end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.tailTicks
#print axioms CVPRelease.SafeStart.entryTicks
#print axioms CVPRelease.SafeStart.Entry.exact_ticks
#print axioms CVPRelease.SafeStart.entry_placed
#print axioms CVPRelease.SafeStart.Entry.law
#print axioms CVPRelease.SafeStart.Entry.here
#print axioms CVPRelease.SafeStart.Entry.ready
#print axioms CVPRelease.SafeStart.Entry.clean_at
#print axioms CVPRelease.SafeStart.Entry.steps
