import ExactCVP.ReleaseTabSelect
import ExactCVP.ReleaseAppendRoots
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTabAllocateEntry
import ExactCVP.ReleaseTabAllocateProjected
import ExactCVP.ReleaseTabAllocateMinimum
import ExactCVP.ReleaseTabAllocateForestTest

/-!
# Paid allocation and stable projected table selection

`caller` has 461 instructions. The first 20 consume the count, base and
frontier in 117, 118 and 113, and the eight durable words 140 through 147
(m, l, matrix, target, original rank, e, b, q). The rest is precisely
`TabSelect.selector`. There is no branch around the call at zero count.

Starting at F, the three u-word arrays hold keys, marks and last positions.
Scores and trim IDs reuse the first two arrays. The distinct table starts
at F+3u, and the returned table at F+3u+ul. The last setup addition sets
113 to F+3u+2ul, which survives selection. Only the live prefixes of the
two row tables are in the write allowance.

## Interfaces

* `from_words` reads the problem entirely from register and memory values.
  `release` uses named mathematical inputs. `placed` packages the same
  execution for subsequent calls, and `allocate_run` supplies `Compose.Runs`.
* `Call.boundary` exposes the actual state at the selector PC.
  `Execution.all_paths` gives deterministic prefixes and exact charged
  costs. `time_formula` separates the single numerical factor u+1.
  `Execution.spaceTrace` bounds changed words, operands, space and peak.
* `Result.comparison` and `Result.order` give the signed inclusive cutoff
  and ordered last-occurrence interpretation of the two ID arrays.
* `after_controller`, `append_placed` and `forest_placed` link at successively
  earlier entry points. `projected_placed` accepts a GramRebase cut,
  including a full cut. `projected_forest` combines the cut with packed
  online records and `tape_placed` identifies the finite-tape result.
  `stage` transports a law over lists at a uniform caller budget while
  retaining each branch's actual price.

Module dependency order for ReleaseTabAllocate by suffix: Layout, Code,
Blocks, Prepare, Frame, Cost, Stable, Call, Placed, Words, Space, Memory,
Link, Append, ForestBank, Forest, Stage, Entry, Projected, Boundary,
Minimum, Tests, ForestTest, then this file.
-/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {P : Program} {a : State}

/-- The two actual machine states witness the handoff, the execution
of the original 441 instructions, and the exact ordered output. No
initialized scratch, density of source layout, full rank or nonemptiness
premise is needed. -/
theorem release (h : Below D m l xs.length) (input : Input D c X y xs a.mem)
    (rep : Represents c X y A t qSq) (live : a.halted = false)
    (code : At P a.pc (program a.pc)) :
    let F := D.free
    let u := xs.length
    let k := (distinct xs).length
    let w := dataWidth c X y xs
    let zs := select (score A t) (margin c.n₀ qSq) xs
    let E := footprint D u l k zs.length
    ∃ (b z : State) (i : ℕ),
      let j := 20+i
      Execution P D c X y A t qSq xs a z j ∧
      run P 20 a = PMF.pure b ∧ b.pc = a.pc+20 ∧ b.halted = false ∧
      At P b.pc (TabSelect.program b.pc) ∧
      TabSelect.Input (buffers D u l) c X y xs b.mem ∧
      b.mem 213 = ((u*l : ℕ) : ℤ) ∧ b.mem 113 = (top F u l : ℤ) ∧
      run P i b = PMF.pure z ∧ z.pc = b.pc+441 ∧
      run P j a = PMF.pure z ∧ z.pc = a.pc+461 ∧ z.halted = false ∧
      Runs (window F m l u w) caller a.mem j E
        (fun v => v = z.mem ∧ Result D c X y A t qSq xs v) ∧
      PrefixIn caller a.mem j E ∧ SameOutside E a.mem z.mem ∧ WritePrefix P a j E ∧
      (∀ n ≤ j, ∀ v ∈ (run P n a).support, SameOutside E a.mem v.mem ∧
        Preserved F u l k zs.length a.mem v.mem) ∧
      DenomRAM.Billed P a z j ∧ PrefixBounds P a j (top F u l) (wordLimit F a.pc m l u w) ∧
      SpaceTrace P a j F m l u w k zs.length ∧
      j ≤ (u+1)*rate m l w u.size ∧ z.time ≤ a.time + timeBound F a.pc m l u w ∧
      E.card = 62 + 3*u + k*l + zs.length*l ∧ E.card ≤ 62 + capacity u l ∧
      z.mem 113 = a.mem 113 + (capacity u l : ℤ) ∧
      z.mem 113 = z.mem 218 + ((u*l : ℕ) : ℤ) ∧ z.mem 218 = (output F u l : ℤ) ∧
      z.mem 41 = (zs.length : ℤ) ∧ z.mem 215 = (k : ℤ) ∧ z.mem 46 < 0 ∧
      AppendRoots.readback l a.mem = xs ∧ AppendRoots.readback l z.mem = xs ∧
      TrimRAM.readRows l z.mem = zs ∧ TableAt z.mem (output F u l) zs.get ∧
      WordsAt z.mem (output F u l) (cw zs) ∧
      TabSelect.Origins (buffers D u l) xs zs z.mem ∧
      (∀ p q : Fin zs.length, p < q → origin F u z.mem p.val < origin F u z.mem q.val) := by
  obtain ⟨z, j, e⟩ := placed h input rep live code
  obtain ⟨b, i, rfl, step⟩ := e.call
  obtain ⟨setup, start, on, suffix, stop, alive, path, pc⟩ := step.boundary
  have hk := TabSelect.distinct_le xs
  have hr := TabSelect.answer_le c A t qSq xs
  have result := e.value
  refine ⟨b, z, i, e, setup, start, on, step.site, step.ready, step.product, step.free,
    suffix, stop, path, pc, alive, e.runs, e.path.prefixIn, e.path.frame, e.path.writes,
    fun n le v mem => ⟨e.path.prefixFrame n le v mem, e.saved n le v mem⟩,
    e.bill, e.words, e.spaceTrace h rep live code, e.path.steps, e.time,
    footprint_card h.high hk .., footprint_bound h.high hk hr l, ?_, ?_, result.out,
    result.count, result.result.active, result.result.slack, input.read, result.original.read,
    result.read, result.cells, (PeelRAM.words_iff ..).mpr result.cells, result.origins, result.stable⟩
  · rw [result.free, top_eq, Nat.cast_add, input.ports.free]
  · rw [result.free, result.out, top, Nat.cast_add]

-- Machine texts, concrete relocations, pointer arithmetic and prices.
#print axioms rawOps
#print axioms spaceOps
#print axioms dataOps
#print axioms prepare
#print axioms TabSelect.selector
#print axioms caller
#print axioms program
#print axioms appendText
#print axioms appendProgram
#print axioms forestText
#print axioms forestProgram
#print axioms bases
#print axioms scalars
#print axioms buffers
#print axioms dense
#print axioms output
#print axioms top
#print axioms capacity
#print axioms positions
#print axioms origin
#print axioms ticks
#print axioms rate
#print axioms timeBound
#print axioms extraSpace

-- Entry, correctness and resources.
#print axioms clean
#print axioms program_length
#print axioms Below.allocation
#print axioms prepare_exact
#print axioms select_placed
#print axioms Call.boundary
#print axioms allocate_run
#print axioms placed
#print axioms release
#print axioms from_words
#print axioms Execution.all_paths
#print axioms Execution.spaceTrace
#print axioms Result.order
#print axioms Result.comparison
#print axioms footprint_card
#print axioms time_formula
#print axioms after_controller
#print axioms projected_placed
#print axioms projected_forest
#print axioms tape_placed
#print axioms append_placed
#print axioms forest_placed
#print axioms stage

-- Boundary executions.
#print axioms empty_placed
#print axioms zero_rank_placed
#print axioms negative_placed
#print axioms Minimum.no_rows
#print axioms Minimum.three_empty
#print axioms Test.relocated
#print axioms Test.two_trees

end CVPRelease.TabAllocate
