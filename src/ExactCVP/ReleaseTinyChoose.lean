import ExactCVP.ReleaseMixedRadix
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseShortestRAM
import ExactCVP.ReleaseTinyChooseCost
import ExactCVP.ReleaseTinyChooseTests

/-!
# Returning deterministic selector for the small-rank arm

The call begins with the enumerated signed rows in memory. Registers
240, 241, 250 and 251 hold n, m, xbase and ybase. Registers 214, 215
and 216 hold the coefficient base, leaf count and score base. Every
other register and the old score buffer may contain arbitrary words.

The fixed text copies the four missing arguments, runs the complete
`ScoreRAM.selectText`, then publishes the winning row address in 202
and the first free address in 204. Registers 33 and 220 retain the
first minimizing ID and its actual integer score. No rank condition,
adjacency test or canonical denominator is used.

* `release` gives a returning run on an arbitrary ordered array, with
  the exact count, frame, score trace and tie rule.
* `from_enumeration` takes the three flat signed buffers directly and
  proves a charged span at any placement, with a polynomial per leaf.
* `contract` and `placed` allow a larger enclosing window.
  `from_memory` gives the tighter endpoint price. `priced` accepts
  upper bounds on just the input widths.
* `Result.address`, `Result.cells` and `Result.read` use the published
  addresses. `access_order` and `cache_at` describe the physical stores
  and subsequent reads. The caller pays separately for enumeration.
-/

namespace CVPRelease.TinyChoose

open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main.Impl.Kit (Span)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Spec (Basis)
open Edge (TableAt RowAt Observed)
open MixedRadix (leaves best)
open Tiny (table leafCount)

variable {m n k p q a out : ℕ} {s : LinftySVP.Algorithm.Memory}
  {A : Basis m n} {t : Fin m → ℚ} {e : ℤ}
  {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n}
  {P : LinftySVP.Algorithm.Program} {x : LinftySVP.Algorithm.State}

/-- The core contract accepts any row representation with the prescribed
list order. The length and positivity of the count are consequences. -/
theorem release (scale : Scaled A t X y e) (order : Ordered A t Z)
    (l : Layout p q a out m n k) (h : Handoff p q a out X y Z s) :
    let w := measured s p q a m n k
    let E := writes out k
    let u := ticks m n k
    k = leafCount n ∧ 0 < k ∧
    Runs (arena s p q a out m n k) text s u E (fun b =>
      Result p q a out w A t e X y Z s b ∧ SameOutside E s b ∧
      b 202 = ((a + index A t * n : ℕ) : ℤ) ∧ b 204 = ((out+k : ℕ) : ℤ) ∧
      RowAt b (b 202).toNat (best A t (table A)) ∧
      (∀ i : Fin k, b 220 ≤ b (out+i.val) ∧ (b 220 = b (out+i.val) → (b 33).toNat ≤ i.val))) ∧
    PrefixIn text s u E ∧ Observed text s (accessLog p q a out X y Z order.positive) ∧
    u = k * (m*(10*n+17)+24) + 11 ∧ E.card = k+26 := by
  intro w E u
  let W := arena s p q a out m n k
  obtain ⟨_, path, r⟩ :=
    exact_result (W := W) scale order l le_rfl h le_rfl (ScoreRAM.window_fits ..)
  exact ⟨order.count, order.positive,
    path.runs ⟨r, path.frame, r.ptr, r.free, r.selected,
      fun i => ⟨(r.minimum i).1, (r.minimum i).2.1⟩⟩, path.writes,
    observed (W := W) order.positive l le_rfl h le_rfl (ScoreRAM.window_fits ..),
    ticks_eq _ _ _ order.positive, space l.high⟩

/-- An enumerator can discharge the handoff one physical row at a time. -/
theorem Handoff.of_codes (ports : Ports p q a out m n (leafCount n) s)
    (matrix : TableAt s p X) (target : RowAt s q y)
    (data : ∀ i < leafCount n, RowAt s (a+i*n) (MixedRadix.decode A t (table A) i)) :
    Handoff p q a out X y (rows A t) s :=
  ⟨ports, matrix, target, fun i => data i.val i.isLt⟩

/-- A direct connection to the library's signed row-major buffer encodings. -/
theorem Handoff.of_words (ports : Ports p q a out m n (leafCount n) s)
    (matrix : WordsAt s p (zm (Matrix.of X))) (target : WordsAt s q (vw y))
    (data : WordsAt s a (cw (leaves A t (table A)))) :
    Handoff p q a out X y (rows A t) s :=
  ⟨ports, Edge.tableAt_iff_words.mpr matrix, Edge.rowAt_iff_words.mpr target,
    (coeff_iff_words (rows_ordered A t)).mpr data⟩

/-- A single deterministic execution from the actual enumeration tape.
The time multiplier depends only on the dimensions, input magnitude widths
and bit lengths of the score base and entry PC. The exact memory endpoint
is also the value published in 204. -/
theorem from_enumeration (scale : Scaled A t X y e)
    (l : Layout p q a out m n (leafCount n)) (ports : Ports p q a out m n (leafCount n) x.mem)
    (matrix : WordsAt x.mem p (zm (Matrix.of X))) (target : WordsAt x.mem q (vw y))
    (data : WordsAt x.mem a (cw (leaves A t (table A))))
    (live : x.halted = false) (code : At P x.pc (program x.pc)) :
    let k := leafCount n
    let w := measured x.mem p q a m n k
    let E := writes out k
    let u := ticks m n k
    ∃ b, ScoreRAM.Returned (out+k) (x.pc+71) w m n P x b 71 u (budget m n k) E ∧
      Span (arena x.mem p q a out m n k) (x.pc+71) P x b u ∧
      Result p q a out w A t e X y (rows A t) x.mem b.mem ∧
      SameOutside E x.mem b.mem ∧ PrefixSafe P x p q a out X y (rows A t) ∧
      b.mem 202 = ((a + index A t * n : ℕ) : ℤ) ∧ b.mem 204 = ((out+k : ℕ) : ℤ) ∧
      RowAt b.mem (b.mem 202).toNat (best A t (table A)) ∧
      WordsAt b.mem a (cw (leaves A t (table A))) ∧
      Chunks.Follows P x (accessLog p q a out X y (rows A t) (MixedRadix.count_pos n)) ∧
      b.time ≤ x.time + k * perLeaf m n w out.size x.pc.size := by
  intro k w E u
  have order := rows_ordered A t
  have h := Handoff.of_words ports matrix target data
  obtain ⟨b, ret, span, res, fr, safe, cost⟩ := from_memory scale order l h live code
  have trace := observed (W := arena x.mem p q a out m n k) order.positive l le_rfl h
    le_rfl (ScoreRAM.window_fits ..)
  exact ⟨b, ret, span, res, fr, safe, res.ptr, res.free, res.selected, res.words,
    trace P x rfl live code, cost.trans (Nat.add_le_add_left (charge_le order out x.pc le_rfl) _)⟩

-- Closed instruction lists, fixed text and placement function.
#print axioms adaptOps
#print axioms ScoreRAM.selectText
#print axioms publishOps
#print axioms text
#print axioms program
#print axioms ticks
#print axioms budget
#print axioms perLeaf
#print axioms rows
#print axioms index
#print axioms clean
#print axioms length

-- Public refinements and their boundary checks.
#print axioms Scaled.score
#print axioms identify
#print axioms Ordered.count
#print axioms physical_exact
#print axioms exact_result
#print axioms contract
#print axioms placed
#print axioms from_memory
#print axioms charge_eq
#print axioms charge_le
#print axioms priced
#print axioms cache_at
#print axioms release
#print axioms Handoff.of_codes
#print axioms Handoff.of_words
#print axioms from_enumeration
#print axioms zero_rank
#print axioms singleton
#print axioms all_zero
#print axioms no_rows
#print axioms Test.positive_half
#print axioms Test.negative_half
#print axioms Test.negative_matrix
#print axioms Test.singular
#print axioms Test.empty_stride
#print axioms Test.later_tie

end CVPRelease.TinyChoose
