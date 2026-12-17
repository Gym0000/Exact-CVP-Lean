import ExactCVP.ReleaseWinners
import ExactCVP.ReleaseSlots
import ExactCVP.ReleaseDistinctRows
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseWinnerRAMExamples

/-!
# First-minimum IDs by indexed selection on the charged RAM

The fixed 82-instruction returning fragment takes u in 210 and the six bases
in 211 through 216, in order keys, scores, last, winner, best score, output.
It returns the count in 220. Other low writes are confined to 20, 21,
23 through 30 and compiler control 256. IDs are zero-based. Stamps are
one-based to distinguish first visits from a visit to occurrence zero.

* `winnerRAM_run` is the compositional Runs contract. `winnerRAM_from_memory`
  reads the specification from the actual entry arrays. `winnerRAM_tables`
  accepts rectangular resident tables and `winnerRAM_after_slots` consumes
  offsets in the key array with K = u.
* `winnerRAM_placed` and `winnerRAM_from_memory_placed` allow any sufficient
  window. `release` specializes the payload allowance to w. Its placement
  witness exposes the actual instruction price, prefix bounds, frame,
  temporary widths, deterministic return and peak space.
* `clear_run`, `select_run` and `collect_run` specify the three physical passes.
  Each has a `Costed.runs` projection with the same postcondition and budget.
  No initial value is required for scratch, count, the indexed arrays or
  the output. Only offsets in the image of the input keys are touched
  in the dictionary, and the output write range stops at the final count.
-/

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {H w u K L : ℕ} {B : Bases} {P : Prog} {s : CPU}

/-- The window parameter ptr is unused by this register ABI. All accessed
data addresses are below H, and the code may be placed independently. -/
def window (H w : ℕ) : Window := ⟨258,H,w,by decide⟩

/-- Explicit log-cost charge for the full selection. -/
def timeBound (H w L u : ℕ) :=
  (1 + 3 * addrBits (max H L) + 2 * (w + addrBits H + 2)) * (69*u+19)

/-- Raw memory release theorem. The same actual run supplies the returned
count and ID sequence, the realized indexed cells, the cost, and the
write restriction at every prefix in any surrounding caller. -/
theorem release (lay : Layout (window H w) B u K) (data : Raw s.mem B u K w)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+82 ≤ L) :
    let key := keysAt s.mem B u
    let score := scoresAt s.mem B u
    let ids := Winners.ids key score
    ∃ z k, Placed (window H w) B K key score L P s z k ∧
      execute P k s = PMF.pure z ∧ z.halted = false ∧ z.pc = s.pc+82 ∧
      z.mem 220 = (ids.length : ℤ) ∧ WordsAt z.mem B.out (ids.map fun i => (i.val : ℤ)) ∧
      readout B z.mem = ids.map (fun i => (i.val : ℤ)) ∧
      Dictionary B key score (List.finRange u) z.mem ∧
      k ≤ 69*u+19 ∧ z.time ≤ s.time + timeBound H w L u ∧
      PrefixIn winnerRAM s.mem k (writes B key ids.length) ∧
      SameOutside (writes B key ids.length) s.mem z.mem ∧
      ∀ j ≤ k, ∀ v ∈ (execute P j s).support,
        Input B key score v.mem ∧ Preserved B key K ids.length s.mem v.mem ∧
        SameOutside (writes B key ids.length) s.mem v.mem ∧
        ∀ a, v.mem a = s.mem a ∨ bitCount (v.mem a) ≤ w + addrBits H + 3 := by
  obtain ⟨z, k, h⟩ := winnerRAM_placed lay data.input data.fit le_rfl live code limit
  refine ⟨z, k, h, h.path.path, h.path.live, h.pc, h.result.count, h.result.words,
    h.result.view, h.result.ready.dict, h.ticks_le, h.time_le, h.prefixIn, h.result.frame, ?_⟩
  intro j hj v hv
  have r := h.every j hj v hv
  refine ⟨r.input, r.saved, r.frame, fun a => ?_⟩
  simpa only [tempWidth, operandWidth_eq, window, Nat.add_assoc] using r.small a

-- Executable fragments and budget in ticks.
#print axioms startOps
#print axioms Radix.nextOps
#print axioms sweep
#print axioms keyOps
#print axioms clearOps
#print axioms stampOps
#print axioms compareOps
#print axioms replaceOps
#print axioms testOps
#print axioms emitOps
#print axioms resetOps
#print axioms clearRow
#print axioms compareOld
#print axioms replaceBest
#print axioms updateRow
#print axioms emitRow
#print axioms clear
#print axioms select
#print axioms collect
#print axioms winnerRAM
#print axioms program
#print axioms ticks
#print axioms sweepTicks

-- Semantics, physical execution and placement.
#print axioms clean
#print axioms size
#print axioms program_length
#print axioms ticks_eq
#print axioms clear_run
#print axioms compareOld_run
#print axioms replaceBest_run
#print axioms update_row
#print axioms select_run
#print axioms Dictionary.lookup
#print axioms emit_row
#print axioms collect_run
#print axioms Result.view
#print axioms winnerRAM_costed
#print axioms winnerRAM_run
#print axioms winnerRAM_capacity
#print axioms winnerRAM_from_memory
#print axioms winnerRAM_tables
#print axioms ids_home
#print axioms winnerRAM_after_slots
#print axioms key_width
#print axioms Placed.instruction
#print axioms Placed.time_le
#print axioms Placed.prefixIn
#print axioms Placed.writePrefix
#print axioms writes_card
#print axioms sparse_space
#print axioms winnerRAM_placed
#print axioms winnerRAM_from_memory_placed
#print axioms release

-- Dirty-memory tests, empty buffers, tied minima and large sparse ranges.
#print axioms empty_run
#print axioms zero_width_run
#print axioms Boundary.empty_at_limit
#print axioms Boundary.zero_tie
#print axioms Boundary.sample_run
#print axioms Boundary.sample_placed

end CVPRelease.WinnerRAM
