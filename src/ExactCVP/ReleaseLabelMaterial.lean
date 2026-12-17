import ExactCVP.ReleaseTwiceCoeff
import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseLabelMaterialTest

/-!
# Paid materialization of ordered matched occurrences

`materialText` is a single returning LinftySVP text. Its first 49 instructions
implement `gatherText`. Its remaining 97 instructions implement `productText`.
Both passes scan occurrences in increasing order. The gather pass reads the
two payload words at offsets 2i and 2i+1, then scans the selected rows in
descending coordinate order. Each signed difference contributes its Euclidean
remainder modulo two. Coordinate zero becomes the least significant bit.

The product pass invokes `MatVec.imageText` on each new coefficient row.
It subtracts twice the original first target from the first image in place.
No denominator clearing, sorting or second target is required by the code.

## Calling convention

* Cells 210, 211 and 212 hold m, n and the cleared matrix base.
* Cells 221 through 224 hold r, the base of A, the base of h and the ID base.
* Cells 225 through 227 hold the sum, difference and packed key bases.
* Cells 228 through 230 hold the first target, midpoint and delta bases.
* Cells 231 through 233 hold one, the occurrence countdown and the forward
  index. Cells 234 through 237 hold row pointers. Cells 238 and 239 hold
  the coordinate countdown and key. Cells 240 through 246 hold signed words,
  the divisor or remainder and the store address.
* The product pass also uses 213, 214 and 216 for the two MatVec pointers
  and enable bit. MatVec uses 20 through 29, 200 and 202. Structured control
  uses 256. No scratch word or output needs initialization.

Each payload occupies consecutive signed words, with row stride n for the
coefficients and m for the products. All bases exceed 256. Read-only arrays
may overlap. The five output arrays are pairwise disjoint and avoid the
inputs. Ends are exclusive. `consecutive_layout` provides one possible layout.

## Interfaces

* `contract` combines exact paid runs, prefix writes, the caller frame and
  word bounds. `Result.at_index` gives the individual memory equations.
* `packed_placed` gives deterministic return in arbitrary enclosing code,
  with time and preservation of every original input at every prefix.
  `from_memory` reads all payloads from the entry state.
* `gather_run` and `product_run` are also available separately. The second
  pass preserves all intermediate rows, keys and original payload IDs.
* `empty`, `no_rows`, `no_columns`, `Result.diagonal` and `Test.signed`
  cover boundary behavior including negative odd and even differences.
-/

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)


variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}
  {C : Twice.Cleared m n}

variable {H L : ℕ} {P : Program} {t : State}

/-- Dropping the k low bits leaves the key for the remaining suffix. -/
theorem drop_low (x : Fin n → ℤ) (k : ℕ) (hk : k ≤ n) :
    (pack x 0).toNat / 2^k = (pack x k).toNat := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : pack x k = 2*pack x (k+1) + x ⟨k,hk⟩ % 2 := pack_step x ⟨k,hk⟩
    have := (pack_bounds x (k+1)).1
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega)]
    omega

theorem Result.key_bit (d : Result b C A h ids z) (i : Fin r) (j : Fin n) :
    (((z (b.label+i.val)).toNat / 2^j.val % 2 : ℕ) : ℤ) =
      Twice.label (A (ids i).1) (A (ids i).2) j := by
  rw [d.material.label i, keys, drop_low _ j.val j.isLt.le, pack_step _ j]
  have := (pack_bounds (diffs A ids i) (j.val+1)).1
  change _ = diffs A ids i j % 2
  omega

/-- Magnitude widths of all five outputs as actually read at their addresses. -/
structure OutputWidths (b : Bases) (r m n w : ℕ) (z : Memory) : Prop where
  plus : ∀ (i : Fin r) (j : Fin n), bits (z (b.plus+i.val*n+j.val)) ≤ w+2
  minus : ∀ (i : Fin r) (j : Fin n), bits (z (b.minus+i.val*n+j.val)) ≤ w+1
  key : ∀ i : Fin r, 0 ≤ z (b.label+i.val) ∧ z (b.label+i.val) < 2^n
  mid : ∀ (i : Fin r) (j : Fin m),
    bits (z (b.mid+i.val*m+j.val)) ≤ MatVec.sumWidth (w+2) n+1
  delta : ∀ (i : Fin r) (j : Fin m),
    bits (z (b.delta+i.val*m+j.val)) ≤ MatVec.sumWidth (w+2) n

theorem Result.widths (d : Result b C A h ids z) (a : Bounds w C A h) :
    OutputWidths b r m n w z := by
  obtain ⟨hp,hq,_⟩ := rows_fit a.rows a.shift ids
  obtain ⟨hx,hy⟩ := result_bits a ids
  constructor
  · intro i j
    rw [d.material.plus i j]
    exact hp i j
  · intro i j
    rw [d.material.minus i j]
    exact hq i j
  · intro i
    rw [d.material.label i]
    exact pack_bounds (diffs A ids i) 0
  · intro i j
    rw [d.mid i j]
    exact hx i j
  · intro i j
    rw [d.delta i j]
    exact hy i j

theorem contract (l : Layout W b u r m n) (d : Entry b C A h ids s)
    (a : Bounds w C A h) (wide : width u n w ≤ W.width) :
    Runs W materialText s (ticks r m n) (writes b r m n) (fun z =>
      Result b C A h ids z ∧ OutputWidths b r m n w z ∧ SameOutside (writes b r m n) s z) ∧
    PrefixIn materialText s (ticks r m n) (writes b r m n) ∧
    ticks r m n = 10+r*(m*(20*n+42)+21*n+61) ∧
    (writes b r m n).card = 32+r*(2*n+1+2*m) := by
  obtain ⟨_, path, res⟩ := material_exact l d a wide
  exact ⟨path.runs ⟨res, res.widths a, path.frame⟩, path.writes, (rate ..).1, writes_card l⟩

theorem packed_placed (l : Layout (window H u n w) b u r m n) (d : Packed b C A h ids t.mem)
    (a : Bounds w C A h) (live : t.halted = false)
    (code : At P t.pc (materialProgram t.pc)) (limit : t.pc+146 ≤ L) :
    ∃ v, Returned (window H u n w) L P t v 146 (ticks r m n) (writes b r m n) ∧
      Result b C A h ids v.mem ∧ OutputWidths b r m n w v.mem ∧
      v.time ≤ t.time + bitCost H L u r m n w ∧
      ∀ k ≤ ticks r m n, ∀ y ∈ (run P k t).support, Packed b C A h ids y.mem := by
  obtain ⟨v, ret, res, time, pre⟩ := material_bit_cost l (packed_iff.mp d) a live code limit
  exact ⟨v, ret, res, res.widths a, time, fun k hk y hy => packed_iff.mpr (pre k hk y hy)⟩

#print axioms gatherText
#print axioms productText
#print axioms materialText
#print axioms gatherProgram
#print axioms productProgram
#print axioms materialProgram
#print axioms pack
#print axioms keys
#print axioms material_clean
#print axioms material_size
#print axioms gather_run
#print axioms product_run
#print axioms material_run
#print axioms Result.at_index
#print axioms Result.equal_keys
#print axioms Result.key_bit
#print axioms contract
#print axioms packed_placed
#print axioms from_memory
#print axioms Test.signed

end CVPRelease.LabelMaterial

