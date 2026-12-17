import ExactCVP.ReleaseRepresent
import ExactCVP.ReleaseTrimRAM
import ExactCVP.ReleaseCleanJointEvents
import ExactCVP.ReleaseCleanJointTests
import ExactCVP.ReleaseCleanJointLarge

/-!
# Physical stable parity winners, minimum, closed threshold and cutoff

`CleanJoint.program pc` is a deterministic, returning fragment. All loops,
including those on the empty stream, use the original RAM instruction set.

| Offset | Length | Code |
| --- | --- | --- |
| 0 | 195 | `Represent.text` computes scores, keys, stable IDs and rows |
| 195 | 6 | `scoreOps` saves the row descriptor and sets stride one |
| 201 | 26 | `DistinctRows.gather` copies the referenced scores |
| 227 | 10 | `trimOps` installs the trim descriptor |
| 237 | 83 | `TrimRAM.trimText` finds the minimum, scans, checks and copies |

## Calling convention

Use the unchanged `Represent.Input` registers 210–216 and 230–235, with
the original matrix, target and coefficient arrays. The saved registers
240–247 contain a, d, e, b, q, the compact score base, the provisional ID
base and the final payload base in that order. Both e and q are positive.
The margin is the unreduced signed fraction b/q. The caller supplies no
values or counts for any intermediate array.

`Layout` separates the three new ranges of capacities u, u and u*n
from one another and all preceding arrays. The representative destination
and the three new bases are at least 258. No writable word is assumed
initialized. `adjacent_placed` provides concrete addresses and derives
the required word and address widths from the input data and placement.

On return, 215 holds the winner count and 216 the compact score base.
Register 220 holds the minimum integer score (zero on empty), 22 the
power of two and 46 the raw count minus that power. Registers 41, 217
and 218 hold the checked count, trim ID base and dense row base. The
original winner IDs are still at the address saved in 234. Trim IDs are
indices into the winner list. `Result.origin` follows both ID arrays.

## Contracts

* `run` gives the compositional RAM contract. `release` ties that contract
  to one placed execution, its exact contents, charge and prefix bounds.
* `Placed.events` identifies both indirect loads and the store per winner
  and the subsequent score reads in the minimum and threshold passes.
* `consumer` takes the actual correction survivors and gives the outputs of
  `CleanList.program` and `Lists.finish` with no geometric hypotheses.
* `from_memory` infers the three resident input arrays. The sparse address
  capacity contributes linearly in n to the address width. See
  `endpoint_bits`, `window_bits`, `time_le` and `space_bound`.
-/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {W : Window} {B : Bases} {c : Params} {m n w dst L : ℕ}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {s : CPU} {P : Prog}

/-- The same return witnesses the physical execution and the compositional
contract at any placement. The time bound includes both descriptor moves,
both gathers, the dictionary operations and the complete checked trim. -/
theorem release (l : Layout W B c dst xs.length m n) (input : Input B c dst X V xs s.mem)
    (fit : Represent.Fits w X V xs) (wide : width c w m n ≤ W.width)
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+320 ≤ L) :
    let u := xs.length
    let ys := CleanList.representatives A t xs
    let raw := CleanList.trim A t ((c.b : ℚ) / c.q) ys
    let out := CleanList.checked c.a c.d raw
    let E := writes B c dst A t X V xs
    ∃ z k, Placed W L B c dst A t X V xs P s z k ∧
      Runs W text s.mem (ticks c u m n) E
        (fun v => v = z.mem ∧ Result s.mem B c dst A t X V xs v) ∧
      execute P k s = PMF.pure z ∧ z.pc = s.pc+320 ∧ z.halted = false ∧
      z.mem 215 = (ys.length : ℤ) ∧ z.mem 216 = (c.scores : ℤ) ∧
      WordsAt z.mem B.work.out ((CleanList.selectIds A t xs).map (fun p => (p.2 : ℤ))) ∧
      Edge.TableAt z.mem B.dest ys.get ∧
      WordsAt z.mem c.scores (ys.map (ScoreRAM.score X V)) ∧
      z.mem 220 = TrimRAM.minimum (values X V ys) ∧
      z.mem 22 = ((2^(c.a+18*c.d) : ℕ) : ℤ) ∧ z.mem 46 + z.mem 22 = (raw.length : ℤ) ∧
      z.mem 217 = (c.ids : ℤ) ∧ z.mem 218 = (dst : ℤ) ∧ z.mem 41 = (out.length : ℤ) ∧
      TrimRAM.readRows n z.mem = out ∧ Edge.TableAt z.mem dst out.get ∧
      WordsAt z.mem dst (List.ofFn (fun j : Fin (out.length*n) => out.get j.divNat j.modNat)) ∧
      k ≤ (u+1)*rate c m n ∧ z.time ≤ s.time + timeBound c u m n W.width (max W.hi L).size ∧
      E.card ≤ 121 + u*(8+2*n) ∧ PrefixIn text s.mem k E ∧ WritePrefix P s k E ∧
      SameOutside E s.mem z.mem ∧
      ∀ j ≤ k, ∀ v ∈ (execute P j s).support, Preserved s.mem B c dst A t X V xs v.mem := by
  obtain ⟨z, k, h⟩ := placed l input fit wide scale qpos live code limit
  have p := h.phase.path
  have r := h.result
  have tr := r.trimmed
  have desc := tr.physical.index.ready.input
  obtain ⟨low, cap, count, _⟩ := r.measured
  exact ⟨z, k, h, h.runs, p.path, p.pc, p.live, desc.resident.count, desc.resident.base,
    r.id_words, tr.physical.input.data, r.score_words, low, cap, count,
    desc.ids, tr.physical.input.dest, tr.length, tr.read, tr.dense, r.words,
    h.steps, h.charge le_rfl, space_bound scale qpos B dst xs, p.prefixIn, p.writes, p.frame, h.every⟩

-- Fixed RAM programs and step prices.
#print axioms Represent.text
#print axioms scoreOps
#print axioms DistinctRows.gather
#print axioms trimOps
#print axioms TrimRAM.trimText
#print axioms gatherText
#print axioms scoredText
#print axioms finishText
#print axioms text
#print axioms program
#print axioms ticks
#print axioms timeBound
#print axioms clean
#print axioms program_length

-- Execution, chronological accesses, frames and consumers.
#print axioms represent_run
#print axioms score_setup
#print axioms gather_exact
#print axioms score_stores
#print axioms trim_setup
#print axioms finish_run
#print axioms run
#print axioms preserved
#print axioms Result.first_minimum
#print axioms Result.origin
#print axioms Result.cutoff
#print axioms placed
#print axioms Placed.events
#print axioms Placed.overflow
#print axioms endpoint_bits
#print axioms time_le
#print axioms space_bound
#print axioms from_memory
#print axioms adjacent_placed
#print axioms consumer_run
#print axioms consumer
#print axioms release

-- Physical boundary cases.
#print axioms empty_placed
#print axioms no_winners
#print axioms zero_stride
#print axioms negative_run
#print axioms overflow_run
#print axioms singleton_placed
#print axioms Large.sparse128
#print axioms Test.handoff
#print axioms Test.threshold_placed
#print axioms Test.equal_cap_placed
#print axioms Test.overflow_placed
#print axioms Test.negative_placed

end CVPRelease.CleanJoint
