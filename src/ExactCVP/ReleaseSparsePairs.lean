import ExactCVP.ReleaseOrientProgram
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseSparsePairsAccess
import ExactCVP.ReleaseSparsePairsCases

/-!
# Paid deterministic sparse pair search

`searchText` is a 129-instruction returning LinftySVP fragment. The caller has
already chosen the sparse side. It supplies actual unsigned lengths u and v,
signed row-major X and Y, a signed shift and the rectangular instance cleared
by `CVPBase.Distance.denominator`. No distinctness or rank hypotheses apply.

| Entry register | Value |
| --- | --- |
| 200, 201 | u, v |
| 203, 204, 205 | bases of X, Y and the shift |
| 206 | answer base, n words |
| 210, 211 | m, n |
| 212, 213 | cleared matrix and target bases |
| 214, 216 | sum and score bases, u*v*n and u*v words |

All these registers and their input regions survive. The program multiplies
the counts into 215. The output cursors 28, 31 and 53 finish one past the
sums, scores and answer. For a nonempty product 33 is the first minimizing
ID, 220 is its key and 50 points to its source row. For an empty product the
answer buffer is zero-filled and 33 and 220 are zero. Register 215 distinguishes
the two cases. Memory outside `searchWrites` is preserved at every prefix.

* `pair_contract` and `word_transfers` expose the table generator and the
  actual load and store ticks in the composed program.
* `search_exact`, `search_contract` and `search_from_memory` work on arbitrary
  integer inputs. `guard_exact` composes the selector with the answer writer.
* `list_exact`, `list_contract` and `list_placed` give the original metric,
  first occurrence, frames, deterministic return and logarithmic price.
  `Result.orient` connects the answer to the sparse branch for bit shifts.
* `packed_layout`, `packed_bits` and `search_space` give an optional placement
  and the writable space. `bypass`, `zero_rank` and `zero_ambient` treat the
  degenerate cases. The `Test` namespace contains closed numerical examples
  over arbitrary old memory.
-/

namespace CVPRelease.SparsePairs

open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm.Structured (SameOutside)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt)
open CVPBase.Distance (key)

variable {H m n w : ℕ} {D : Bases} {s : LinftySVP.Algorithm.Memory}
  {A : Basis m n} {t : Fin m → ℚ} {xs ys : List (Coeff n)} {h : Coeff n}

/-- Direct list-facing return, with the exact same Cartesian order for the
coefficient table, integer keys and first-minimum decision. -/
theorem sparse_run (lay : Layout (window H A t w xs.length ys.length) D m n xs.length ys.length)
    (input : Resident D A t xs ys h s)
    (hx : ∀ x ∈ xs, Fits w x) (hy : ∀ y ∈ ys, Fits w y) (hh : Fits w h) :
    let c := xs.length*ys.length
    let zs := Orient.pairSums h xs ys
    Runs (window H A t w xs.length ys.length) searchText s (searchTicks c m n)
      (searchWrites D c n) (fun b =>
        Resident D A t xs ys h b ∧ SameOutside (searchWrites D c n) s b ∧
        b 215 = (c : ℤ) ∧ TableAt b D.sums zs.get ∧ WordsAt b D.scores (zs.map (key A t)) ∧
        RowAt b D.answer (CleanList.choose A t zs) ∧
        (0 < c → First D A t zs b) ∧ (c = 0 → RowAt b D.answer (0 : Coeff n)) ∧
        b 28 = ((D.sums+c*n : ℕ) : ℤ) ∧ b 31 = ((D.scores+c : ℕ) : ℤ) ∧
        b 53 = ((D.answer+n : ℕ) : ℤ)) ∧
    PrefixIn searchText s (searchTicks c m n) (searchWrites D c n) ∧
    searchTicks c m n ≤ 64*((c+1)*(m+1)*(n+1)) := by
  intro c zs
  obtain ⟨_, path, result⟩ := list_exact lay input hx hy hh
  obtain ⟨count, sums, scores, dest, _⟩ := result.endpoints
  exact ⟨path.runs ⟨result.integer.input, path.frame, count, result.sums, result.keys,
    result.answer, result.first, fun zero => (result.empty zero).1, sums, scores, dest⟩,
    path.writes, search_rate ..⟩

#print axioms rows
#print axioms pairText
#print axioms pairProgram
#print axioms copyText
#print axioms emptyText
#print axioms guardedText
#print axioms searchText
#print axioms searchProgram
#print axioms pair_clean
#print axioms search_clean
#print axioms search_size
#print axioms pair_contract
#print axioms word_transfers
#print axioms guard_exact
#print axioms search_exact
#print axioms search_from_memory
#print axioms sparse_run
#print axioms list_contract
#print axioms list_placed
#print axioms Result.orient
#print axioms Result.scaled
#print axioms packed_layout
#print axioms packed_bits
#print axioms search_space
#print axioms bypass
#print axioms zero_rank
#print axioms zero_ambient
#print axioms Test.signed_tie
#print axioms Test.empty_sides
#print axioms Test.both_zero
#print axioms Test.two_columns

end CVPRelease.SparsePairs
