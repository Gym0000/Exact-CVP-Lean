import ExactCVP.ReleaseParityKeys
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseDistinctRows
import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseRepresentExample

/-!
# Returning RAM program for the representative stage of CleanList

The fixed 195-instruction fragment runs the following code consecutively.

| Offset | Length | Operation |
| --- | --- | --- |
| 0 | 44 | `ScoreRAM.tableText` scores the signed input rows |
| 44 | 10 | `parityOps` installs the parity descriptor |
| 54 | 109 | `ParityKeys.text` packs keys and emits stable winner IDs |
| 163 | 6 | `gatherOps` installs the copy descriptor |
| 169 | 26 | `DistinctRows.gather` writes consecutive signed output rows |

## Calling convention

* Registers 210 through 216 hold m, n, the matrix base, target base,
  coefficient base, number u of input rows, and score base.
* Registers 230 through 235 hold the key, last stamp, winning ID, best
  score, ID output and dense output bases.
* The input consists of integer X and V at any common positive scale
  for A and t, and the original signed coefficient rows of stride n.
  No initialization is required in any writable array or temporary.
* Each dictionary has address capacity 2^n. Only observed offsets can
  be written. The score, key and ID ranges have capacity u each. The
  dense destination has capacity u*n. `Layout` permits arbitrary bases
  with the stated separation. `adjacent` provides a concrete layout.
* Registers 22 and 220 return the number of representatives. Registers
  217, 218, 219 and 204 return the dense destination, original source,
  stride and ID base. Both tables, the ID stream, and the cleared matrix
  and target are available to the next fragment.

## Contracts

`run` is the composable contract. `release` includes the actual execution,
log cost, prefix frame and the physical ordered results. `pipeline` gives
the five intermediate spans in the caller, with the original score and
gather access traces. `Result.read` relates each output row to the
winning occurrence in entry and return memory. `Result.first_minimum`
handles ties using original squared distances.

`from_memory` infers the three input arrays from the descriptor.
`adjacent_placed` also derives the width and code limit, with an explicit
address bound. `canonical_run` specializes to the product denominator
and derives the clearing width from the original rational encoding.
Clearing, correction and trimming are outside this fragment.
-/

namespace CVPRelease.Represent

open LinftySVP.Layered.Main (Window)
open LinftySVP.Algorithm renaming Program → Prog, State → CPU, run → execute
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured renaming At → AtPC
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn WordsAt)
open RSA.RAM.Lib.Compose (Runs)
open Split (IntTable)

variable {m n w L : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {xs : List (Spec.Coeff n)} {s : CPU} {P : Prog}
  {A : Spec.Basis m n} {t : Fin m → ℚ} {e : ℤ}

/-- The same physical run realizes the compositional contract and the
ordered dense output. Both source and destination can be read directly
from the returned descriptor. All prefix guarantees allow arbitrary
previous contents in the sparse dictionary and the output buffers. -/
theorem release (lay : Layout W B xs.length m n) (input : Input B X V xs s.mem)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width)
    (scale : Scaled A t e X V) (live : s.halted = false)
    (code : AtPC P s.pc (program s.pc)) (limit : s.pc+195 ≤ L) :
    let u := xs.length
    let ys := CleanList.representatives A t xs
    let pairs := CleanList.selectIds A t xs
    let E := writes B X V xs
    let d := (max W.hi L).size
    Runs W text s.mem (ticks u m n) E (Result s.mem B A t X V xs) ∧
    ∃ z k, Placed W B A t X V xs L P s z k ∧
      execute P k s = PMF.pure z ∧ z.pc = s.pc+195 ∧ z.halted = false ∧
      z.mem 22 = (ys.length : ℤ) ∧ z.mem 220 = (ys.length : ℤ) ∧
      z.mem 217 = (B.dest : ℤ) ∧ z.mem 218 = (B.source : ℤ) ∧
      z.mem 219 = (n : ℤ) ∧ z.mem 204 = (B.work.out : ℤ) ∧
      ParityKeys.readPairs B.work z.mem = pairs ∧
      WordsAt z.mem B.work.out (pairs.map (fun p => (p.2 : ℤ))) ∧
      List.ofFn (Edge.tableView z.mem B.dest (z.mem 22).toNat n) = ys ∧
      WordsAt z.mem B.dest (List.ofFn (fun j : Fin (ys.length*n) => ys.get j.divNat j.modNat)) ∧
      Edge.TableAt z.mem B.source xs.get ∧
      (∀ i : Fin u, z.mem (B.work.scores+i.val) = ScoreRAM.score X V (xs.get i) ∧
        z.mem (B.work.keys+i.val) = ParityKeys.key (xs.get i)) ∧
      k ≤ u * rate m n + 52 ∧ z.time ≤ s.time + timeBound u m n W.width d ∧
      E.card ≤ 62 + 6*u + ys.length*n ∧
      PrefixIn text s.mem k E ∧ WritePrefix P s k E ∧ SameOutside E s.mem z.mem ∧
      ∀ j ≤ k, ∀ b ∈ (execute P j s).support, Preserved B X V xs s.mem b.mem := by
  obtain ⟨y, z, i, start, _, _, _, last, _, h⟩ := pipeline lay input fit wide scale live code limit
  have full := start.phase.join last.phase live code
  have r := h.result
  have args := r.output.ready.args
  have contract : Runs W text s.mem (ticks xs.length m n) (writes B X V xs)
      (Result s.mem B A t X V xs) :=
    ⟨z.mem, _, full.trace.steps, h.tick_bound, r, h.path.frame, h.path.prefixIn⟩
  have card := writes_card B X V xs
  rw [scale.count xs] at card
  exact ⟨contract, z, _, h, h.path.path, h.path.pc, h.path.live, r.rows.count, r.count,
    args.dest, args.source, args.stride, args.stream, r.pairs, r.words, r.view, r.dense_words,
    r.output.saved.rows, fun j => ⟨r.output.values j,
      (r.output.offsets j).trans (ParityKeys.keys_cast xs j)⟩,
    h.tick_bound.trans_eq (ticks_eq ..), h.charge le_rfl, card,
    h.path.prefixIn, h.path.writes, h.path.frame, h.every⟩

-- Executable code and deterministic bounds.
#print axioms ScoreRAM.tableText
#print axioms parityOps
#print axioms ParityKeys.text
#print axioms gatherOps
#print axioms DistinctRows.gather
#print axioms selectText
#print axioms copyText
#print axioms text
#print axioms program
#print axioms selectTicks
#print axioms copyTicks
#print axioms ticksFor
#print axioms ticks
#print axioms rate
#print axioms timeBound

-- Arithmetic, order, composition and physical execution.
#print axioms Scaled.value
#print axioms Scaled.le
#print axioms Scaled.lt
#print axioms Scaled.tie
#print axioms Scaled.pairs
#print axioms Scaled.stream
#print axioms Scaled.gather
#print axioms canonical
#print axioms clean
#print axioms program_length
#print axioms parity_exact
#print axioms select_run
#print axioms gather_setup_exact
#print axioms copy_run
#print axioms integer_run
#print axioms run_precise
#print axioms run
#print axioms Result.read
#print axioms Result.first_minimum
#print axioms Result.ordered
#print axioms Result.view
#print axioms Result.original
#print axioms preserved
#print axioms writes_card
#print axioms canonical_run
#print axioms placed
#print axioms from_memory
#print axioms from_memory_placed
#print axioms pipeline
#print axioms ticks_eq
#print axioms time_le
#print axioms endpoint_bits
#print axioms word_bits
#print axioms adjacent_placed
#print axioms release

-- Boundary cases and signed physical example.
#print axioms empty_run
#print axioms zero_stride
#print axioms no_residuals
#print axioms Test.noncanonical
#print axioms Test.pairs
#print axioms Test.signed_placed

end CVPRelease.Represent
