import ExactCVP.ReleaseWinnerRAM
import ExactCVP.ReleaseWinnerClient
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseParityKeysExamples
import ExactCVP.ReleaseParityKeysSparse

/-!
# Signed row-major parity keys and ordered CleanList winner IDs

The entry point is `program pc`, the lowering of a single closed 109-instruction
`text`. Its 27-instruction `packText` is followed immediately by the 82 instructions
of `WinnerRAM.winnerRAM`. Both return to the next instruction. There is no
halting instruction, score computation, or input-dependent code construction.

## Read-only descriptor and data

* Register 202 holds n, and 217 holds p. The coefficient of occurrence i at
  coordinate j is the signed integer at p + i*n + j. Each row is stored
  consecutively even when equal to another row.
* Register 210 holds u, the length of the occurrence list. Registers 211 through
  216 hold the six `WinnerRAM.Bases` in order, namely keys, scores, last stamps,
  winning IDs, best scores and output. Scores are resident signed integers in
  ID order. For `release` they are the cleared distance keys of `WinnerClient.score`.
* `Layout` specifies exclusive ends and separation above cell 256. The coefficient
  and score arrays may overlap. The remaining arrays are disjoint from both
  sources and from one another. The three dictionaries each have address
  capacity 2^n. Keys, scores and output each have capacity u.

## Writes and returned memory

The packer counts rows and coordinates down. It loads once per coordinate and
uses integer Euclidean remainder by 2, doubling the accumulator before adding
the digit. Coordinate zero becomes the low bit. Each original ID receives
one key. The winner sweeps then visit IDs in increasing order. They clear
stamps only for observed keys, compare on a strict improvement, and emit
at last occurrences. At each observed offset the three dictionary words
are the last ID plus one, the earliest minimizing ID and its score.

Register 220 returns the count c. Exactly the first c output slots contain
the ordered zero-based winning IDs. `readPairs` recovers both IDs using the
stamps, and `readRows` reads the representatives from the preserved source.
The only other low writes are in 20 through 30 and compiler control 256.
No initial conditions are imposed on any writable word.

## Contracts

* `pack_contract`, `pack_placed`, `Placed.load_at` and `Placed.store_at` describe
  the exact packer trace, including the actual effective addresses and words.
* `run` and `from_memory` accept arbitrary scores. `clean_run` and `release`
  specialize to CleanList. `from_score_words` accepts the word layout returned
  by `ScoreRAM.list_run` once the caller has installed this descriptor.
* `adjacent_clean` derives the payload width from the two source regions alone.
  Its address bound uses only n and the bit lengths of p, u and the code limit.
  `Placed` records the same execution's phase boundary, prefix frames, charged
  time, deterministic return, actual write targets and peak space.
-/

namespace CVPRelease.ParityKeys

open LinftySVP.Layered.Main (Window)
open LinftySVP.Algorithm renaming Program → Prog, State → CPU, run → execute, space → ramSpace
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured renaming At → AtPC
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn WordsAt)
open RSA.RAM.Lib.Compose (Runs)
open WinnerRAM (Bases)

variable {W : Window} {B : Bases} {m n p L : ℕ} {A : Spec.Basis m n} {t : Fin m → ℚ}
  {xs : List (Spec.Coeff n)} {P : Prog} {s : CPU}

/-- A compositional run and its arbitrarily placed physical execution.
The charged time includes indirect transfers and the code-placement cost.
The peak bound is relative to arbitrary existing memory and earlier peak.
Every prefix preserves both input tables, the descriptor, the unobserved
dictionary entries and the unused output suffix. -/
theorem release (lay : Layout W p B xs.length n)
    (input : Input p B xs (WinnerClient.score A t xs) s.mem)
    (hx : Edge.FitsTable W.width xs.get) (hs : Edge.Fits W.width (WinnerClient.score A t xs))
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+109 ≤ L) :
    let u := xs.length
    let score := WinnerClient.score A t xs
    let E := writes B xs score
    let ids := CleanList.selectIds A t xs
    let d := (max W.hi L).size
    Runs W text s.mem (ticks u n) E (Selected s.mem p B A t xs) ∧
    ∃ z k, Placed W p B xs score L P s z k ∧
      execute P k s = PMF.pure z ∧ z.pc = s.pc+109 ∧ z.halted = false ∧
      Selected s.mem p B A t xs z.mem ∧
      z.mem 220 = (ids.length : ℤ) ∧ WordsAt z.mem B.out (ids.map (fun q => (q.2 : ℤ))) ∧
      WinnerRAM.readout B z.mem = ids.map (fun q => (q.2 : ℤ)) ∧
      readPairs B z.mem = ids ∧ readRows p n B z.mem = CVP.NearTable.representatives A t xs ∧
      (∀ i : Fin u, z.mem (B.keys+i.val) = key (xs.get i)) ∧
      k ≤ u*(10*n+83)+24 ∧ z.time ≤ s.time + timeBound u n W.width d ∧
      z.peak ≤ max s.peak (ramSpace s.mem + spaceBound u W.width d) ∧
      E.card ≤ 23+5*u ∧ PrefixIn text s.mem k E ∧ WritePrefix P s k E ∧
      SameOutside E s.mem z.mem ∧
      ∀ j ≤ k, ∀ v ∈ (execute P j s).support, PrefixResult W p B xs score L s v := by
  obtain ⟨z, k, r⟩ := placed lay input hx hs live code limit
  have selected := r.result.selected
  exact ⟨clean_run lay input hx hs, z, k, r, r.path.path, r.path.pc, r.path.live, selected,
    selected.count, selected.words, selected.view, selected.pairs, selected.rows, r.result.key_at,
    r.path.bound.trans_eq (rate ..), r.time_le le_rfl, r.space_le le_rfl, writes_card ..,
    r.path.prefixIn, r.path.writes, r.path.frame, r.every⟩

-- Closed texts and their lowering.
#print axioms encode
#print axioms key
#print axioms keys
#print axioms digitOps
#print axioms rowText
#print axioms initOps
#print axioms addressOps
#print axioms storeOps
#print axioms packBody
#print axioms packText
#print axioms packProgram
#print axioms WinnerRAM.winnerRAM
#print axioms text
#print axioms program
#print axioms ticks
#print axioms timeBound
#print axioms spaceBound

-- Semantics, composition, cost, and physical boundary tests.
#print axioms clean
#print axioms program_length
#print axioms key_range
#print axioms key_eq_iff
#print axioms keys_lt
#print axioms keys_same
#print axioms pairs_eq
#print axioms ids_eq
#print axioms gather_eq
#print axioms row_exact
#print axioms pack_contract
#print axioms pack_placed
#print axioms Placed.load_at
#print axioms Placed.store_at
#print axioms Placed.keys_live
#print axioms run
#print axioms clean_run
#print axioms from_memory
#print axioms from_score_words
#print axioms Result.lookup
#print axioms Selected.ordered
#print axioms Selected.first_minimum
#print axioms writes_card
#print axioms space_bound
#print axioms placed
#print axioms endpoint_bits
#print axioms adjacent_clean
#print axioms release
#print axioms empty_run
#print axioms zero_stride
#print axioms Test.signed_placed
#print axioms Test.sparse_placed

end CVPRelease.ParityKeys
