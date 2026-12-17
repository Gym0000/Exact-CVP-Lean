import ExactCVP.ReleaseTableRows
import ExactCVP.ReleaseDistinctRows
import ExactCVP.ReleaseDedupPayload
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseTrimRAM
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseTabSelectLinked

/-!
# Paid selection for a projected table

`selector` is one deterministic returning text of 441 instructions. The
matrix has p rows and n columns. The tolerance multiplies the original b/q
by the cube of the original rank n₀. Each coefficient row consists
of n signed words. There is no parity or full-rank premise for selection.

## Entry and return

* 210, 211, 212 hold the raw base, raw count u and stride n. Cells 214
  through 217 point to key, mark, original ID and dense row storage.
* 230 through 235 hold p and the matrix, target, score, trim ID and output
  bases. Cells 236 through 239 hold n₀, e, b, q. The matrix and target are
  e times the rational inputs. The original qSq is b/q.
* The width scan initializes 213. DistinctRows returns the live count in
  22. The adapter transfers it to 215, measures u by halving, and leaves
  its binary length in 200. Scoring consumes the live prefix. The margin
  block then installs d = 0, e, n₀³ b and q in 201 through 204. The closed
  comparison in TrimRAM multiplies the margin numerator by e².
* 41 is the output count, 218 the output base and 220 the integer minimum
  (zero on empty input). The signed slack in 46 is strictly negative.
  The power in 22 cannot reject an output, including at u = 0.

## Interfaces

* `release` gives the physical run, both prefix guarantees, charge and
  exact ordered read-back for the compact allocation. It reuses the key
  and mark arrays for scores and trim IDs. The remaining original ID table
  identifies the last occurrence of each output.
* `selector_run`, `contract`, `selector_placed` and `from_memory` allow other
  compatible layouts. `resident_run` and `resident_placed` start at the
  156-instruction suffix after exact deduplication. `pipeline` exhibits the
  intermediate machine states, their count equalities and the access logs.
* `projected_run` specializes the result to an actual GramRebase cut.
  `of_cut` supplies the same semantics for the placed entry.
* `Result.scores` interprets each stored integer score. `Result.id_iff`
  gives the exact closed comparison on the physical score and minimum.
* `time_formula` isolates the single factor u+1. `dataWidth_le_iff` identifies
  the least sufficient input magnitude length. `footprint_card` counts the
  compact write allowance using the two actual output lengths.
* `SpaceTrace` covers every changed word and every actual operand, including
  indirect transfers, then bounds sparse storage and the recorded peak at
  every prefix. `DenomRAM.Billed` identifies the elapsed time of each
  prefix with the sum of the charges of the instructions fetched there.

Input tables and pointer descriptors are resident premises. All working
registers, output buffers and unused tails can start dirty. The price
includes the signed width scan, packing, deduplication, both register
handoffs, scoring, filtering and the final gather.
-/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {p n base : ℕ} {c : Scalars} {X : IntTable p n} {y : Fin p → ℤ}
    {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ} {xs : List (Coeff n)}
    {P : Program} {a : State}

/-- Every live slot still contains its exact projected score on return. -/
theorem Result.scores {B : Buffers} {m : Memory} (h : Result B c X y A t qSq xs m)
    (rep : Represents c X y A t qSq) (i : Fin (distinct xs).length) :
    (m (B.scores+i.val) : ℚ) = (c.e : ℚ)^2 * score A t ((distinct xs).get i) := by
  have word : m (B.scores+i.val) = ScoreRAM.score X y ((distinct xs).get i) :=
    h.physical.index.ready.input.resident.data i
  rw [word, TableRows.score_eq, rep.score_scaled]

/-- If the resident roots come from a tape, the same slot order realizes
the table for that tape. Sampling and root construction are external. -/
theorem Result.rows {B : Buffers} {m : Memory} {j w R bits : ℕ}
    {order : TableRows.Order n} {sample : Front.Bits bits → Coeff n}
    {tape : TableRows.Tape n j w bits R}
    (h : Result B c X y A t qSq (TableRows.raw order j w R sample tape) m) :
    TrimRAM.readRows n m = TableRows.rows A t qSq c.n₀ order j w R sample tape :=
  h.read

/-- On the actual returned table there is a single global inclusive
comparison. The unreduced denominator and original rank appear directly. -/
theorem Result.id_iff {B : Buffers} {m : Memory} (h : Result B c X y A t qSq xs m)
    (i : Fin (distinct xs).length) :
    i.val ∈ TrimRAM.readIDs m ↔
      (m (B.scores+i.val) - m 220) * c.q ≤ c.e^2 * ((c.n₀ : ℤ)^3 * c.b) := by
  have word : m (B.scores+i.val) = ScoreRAM.scores X y (distinct xs).get i :=
    h.physical.index.ready.input.resident.data i
  rw [h.ids, TrimRAM.survivors_eq, List.mem_map, word, h.physical.index.ready.low]
  have test : TrimRAM.accept (params B c xs.length) (ScoreRAM.scores X y (distinct xs).get) i =
      true ↔ _ := decide_eq_true_iff
  simp only [TrimRAM.Params.rhs, params, Scalars.cubic] at test
  rw [pow_two, pow_succ, pow_two, ← test]
  constructor
  · rintro ⟨j, mem, eq⟩
    have same : j = i := Fin.ext eq
    subst j
    exact (List.mem_filter.mp mem).2
  · exact fun hit => ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hit⟩, rfl⟩

/-- Main compact entry. The same return memory and instruction count
witness the compositional judgment and the caller's charged execution. -/
theorem release (hi : 258 ≤ base)
    (h : Input (adjacent base p n xs.length) c X y xs a.mem)
    (rep : Represents c X y A t qSq)
    (live : a.halted = false) (code : At P a.pc (program a.pc)) :
    let u := xs.length
    let k := (TableRows.distinct xs).length
    let B := adjacent base p n u
    let w := dataWidth c X y xs
    let zs := TableRows.select (TableRows.score A t) (TableRows.margin c.n₀ qSq) xs
    let E := footprint B u n k zs.length
    ∃ (z : State) (j : ℕ),
      Runs (sizedWindow base c X y xs) selector a.mem j E
        (fun v => v = z.mem ∧ Result B c X y A t qSq xs v) ∧
      PrefixIn selector a.mem j E ∧ SameOutside E a.mem z.mem ∧
      run P j a = PMF.pure z ∧ z.pc = a.pc+441 ∧ z.halted = false ∧
      DenomRAM.Billed P a z j ∧ SpaceTrace P a j base p n u w k zs.length ∧
      WritePrefix P a j E ∧ PrefixBounds P a j (top base p n u) (wordLimit base a.pc p n u w) ∧
      (∀ i ≤ j, ∀ v ∈ (run P i a).support, SameOutside E a.mem v.mem ∧
        Preserved base p n u k zs.length a.mem v.mem) ∧
      E.card = 51 + 3*u + k*n + zs.length*n ∧
      j ≤ (u+1)*rate p n w u.size ∧ z.time ≤ a.time + timeBound base a.pc p n u w ∧
      Result B c X y A t qSq xs z.mem ∧ Origins B xs zs z.mem ∧
      z.mem 215 = (k : ℤ) ∧ z.mem 203 = (c.n₀ : ℤ)^3 * c.b ∧
      z.mem 22 = ((2^u.size : ℕ) : ℤ) ∧ z.mem 46 < 0 ∧
      z.mem 41 = (zs.length : ℤ) ∧ TrimRAM.readRows n z.mem = zs ∧ TableAt z.mem B.out zs.get := by
  obtain ⟨z, j, path, actual, pc, out, origins, space, keep⟩ := adjacent_placed hi h rep live code
  obtain ⟨words, price⟩ := path.limits
  obtain ⟨bill, used⟩ := resource_trace hi h rep live code actual path.path path.live
  have cubic : z.mem 203 = (c.n₀ : ℤ)^3 * c.b := by
    rw [out.returned.2.2.2.2.1, Scalars.cubic, pow_succ, pow_two]
  exact ⟨z, j, actual.runs ⟨rfl, out⟩, path.prefixIn, path.frame, path.path, pc, path.live,
    bill, used, path.writes, words, fun i le v mem => ⟨path.prefixFrame i le v mem, keep i le v mem⟩,
    space, path.steps, price, out, origins, out.active, cubic, out.cap, out.slack,
    out.length, out.read, out.dense⟩

/-- Fraction-free projection supplies both inputs with the very same
scale. Only this construction of the projected inputs requires rank and
cut hypotheses. The tolerance still uses the original b/q and n₀. -/
theorem projected_run {k n₀ : ℕ} {M : GramCore.Data p n} {v : GramCore.Column p}
    {D b q : ℤ} {s : Memory} {roots : List (Coeff (n-k))}
    (gram : GramRebase.Represents M v D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ n) (hq : 0 < q) (hi : 258 ≤ base)
    (h : Input (adjacent base p (n-k) roots.length)
      ⟨n₀, GramRebase.scale M v D k, b, q⟩ (GramRebase.projected M v k)
      (GramCore.run M v k).target roots s) :
    let B := adjacent base p (n-k) roots.length
    let c : Scalars := ⟨n₀, GramRebase.scale M v D k, b, q⟩
    let W := sizedWindow base c (GramRebase.projected M v k) (GramCore.run M v k).target roots
    let zs := select (score (Projector.image A k) (RationalChart.projectOff A k t))
      (margin n₀ ((b : ℚ)/q)) roots
    Runs W selector s ((roots.length+1) * rate p (n-k)
      (dataWidth c (GramRebase.projected M v k) (GramCore.run M v k).target roots)
      roots.length.size)
      (footprint B roots.length (n-k) (distinct roots).length zs.length)
      (fun m => m 41 = (zs.length : ℤ) ∧ TrimRAM.readRows (n-k) m = zs ∧
        TableAt m B.out zs.get ∧ m 46 < 0) := by
  have rep := of_cut gram full hk n₀ b q hq
  have fit := bounds_data ⟨n₀, GramRebase.scale M v D k, b, q⟩ (GramRebase.projected M v k)
    (GramCore.run M v k).target roots
  have bound := ticks_le p (n-k) (distinct_le roots) (DedupPayload.dataWidth_le_iff.mpr fit.rows)
  exact (adjacent_run hi h rep).mono (Finset.Subset.refl _) bound
    fun _ _ done => ⟨done.length, done.read, done.dense, done.slack⟩

-- Executable arithmetic, fixed texts and budgets.
#print axioms Scalars.cubic
#print axioms digits
#print axioms params
#print axioms answer
#print axioms countOps
#print axioms routeOps
#print axioms marginOps
#print axioms prepare
#print axioms dedupText
#print axioms residentText
#print axioms residentProgram
#print axioms selector
#print axioms program
#print axioms adjacent
#print axioms top
#print axioms dataWidth
#print axioms prepareTicks
#print axioms filterBudget
#print axioms residentTicks
#print axioms bitCost
#print axioms width
#print axioms ticks
#print axioms rate
#print axioms wordLimit
#print axioms timeBound
#print axioms transient
#print axioms extraSpace

-- Interpretation, physical handoffs, prices and return.
#print axioms clean
#print axioms program_length
#print axioms Represents.score_scaled
#print axioms trim_distinct
#print axioms never_overflows
#print axioms Represents.selected
#print axioms resident_run
#print axioms resident_placed
#print axioms dedup_run
#print axioms selector_run
#print axioms contract
#print axioms selector_placed
#print axioms from_memory
#print axioms pipeline
#print axioms footprint_bound
#print axioms footprint_card
#print axioms time_formula
#print axioms Result.scores
#print axioms Result.rows
#print axioms Result.id_iff
#print axioms word_trace
#print axioms resource_trace
#print axioms release
#print axioms projected_run

-- Kernel-checked boundary executions.
#print axioms empty_run
#print axioms zero_stride_run
#print axioms negative_run
#print axioms Boundary.large_run
#print axioms Test.sample_cost
#print axioms Test.signed_run
#print axioms Test.tied_run
#print axioms Test.relocated

end CVPRelease.TabSelect
