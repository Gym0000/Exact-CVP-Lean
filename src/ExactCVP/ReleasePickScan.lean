import ExactCVP.ReleasePick
import ExactCVP.ReleaseVarianceRAM
import ExactCVP.ReleaseLevelReuse
import ExactCVP.ReleasePickScanDirty

/-!
# Physical short-prefix and window-score scans

All programs return live at the next PC. `scan` has 26 instructions and
`pair` has 68, independently of the dimension, rank and index. In both,
200–204 contain numerator base, numerator stride, denominator base,
denominator stride and length m. Addresses are base + j * stride. The
input words satisfy `Represents`, with arbitrary common factors. The
array locations must avoid the applicable write set. Bases above 256
always suffice, and the two read-only views need not be disjoint.

* `scan_release` reads budget, numerator and denominator of s² at 30–32
  and returns the number of consecutive successes in 20. It writes only
  20–28 and 256. `scan_trace` gives exact clocked load and branch events.
  The width allowance is 4H + 3 for input magnitude length H.
* `pair_release` takes n, N, R, numerator and denominator of the variance
  in 205–209. R is supplied as N^(24*i). The two calls have budgets 1 and
  n even when m differs from n. It writes only 20–28, 30–37 and 256.
  Lower cut, upper cut and gap are returned in 33, 20 and 34. The width
  allowance is 36H + 3. `pair_trace` gives the exact paired timeline.
* `uniform_run` and `uniform_placed` provide one budget covering the
  finite search. `PairInput.reenter` describes changing R between calls.
  Neither computing R nor searching the indices is part of this fragment.
* `prepared_placed` handles the unmodified row-major LevelReuse cache
  with an extra two instructions. See `CacheInput` and `Prepared` for its
  registers. `projected_run` gives the geometric ranks on a projected suffix.
* `Execution.budget` bounds the time and space of a placed execution
  using only address bit lengths. `Execution.cost` gives the real clock
  sum. The input and output assertions are for the same witness as the
  prefix write restriction. All scratch and control cells may start dirty.

The boundary theorems include `empty_exact`, `ties_exact`, `stop_exact`,
`pass_all_exact`, `zero_budget_exact`, `zero_scale_exact`, `clamp_negative`
and a placed example `dirty_pair` with distinct strides.
-/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

variable {m n i H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}
variable {b : ℕ}

/-- A descriptor with both bases above the register bank implies all
three separation conditions, without any stride restrictions. -/
theorem high_apart (nb : 256 < d.nb) (db : 256 < d.db) (m : ℕ) :
    Apart d m scanWrites ∧ Apart d m pairWrites ∧ Apart d m cacheWrites := by
  have sep : Apart d m cacheWrites := by
    constructor <;> intro r <;>
      simp only [Arrays.num, Arrays.den, cacheWrites, Finset.mem_insert, mem_pair] <;> omega
  exact ⟨sep.sub (subset_pair.trans pair_sub), sep.sub pair_sub, sep⟩

/-- The concrete words at the specified addresses. This is a logical
view of the entry memory, with no additional runtime array. -/
def view (u : Memory) (d : Arrays) (m : ℕ) (j : Fin m) : Fraction :=
  ⟨u (d.num j.val), u (d.den j.val)⟩

theorem resident_of_header
    (header : WordsAt u 200 [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m]) :
    Resident (view u d m) d u := by
  simp only [wordsAt_cons, wordsAt_nil, and_true] at header
  exact ⟨header.1, header.2.1, header.2.2.1, header.2.2.2.1, header.2.2.2.2,
    fun _ => rfl, fun _ => rfl⟩

/-- Word-level entry for the standalone scan. -/
theorem scan_release (sep : Apart d m scanWrites)
    (header : WordsAt u 200 [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m])
    (args : WordsAt u 30 [↑b, p.num, p.den])
    (hx : ∀ j, Represents (view u d m j) (xs j)) (hs : Represents p s) :
    Runs (scanWindow (view u d m) d b p) scan u (scanTicks (Pick.visits (Pick.scan xs b s)))
      scanWrites (fun v => v 20 = ((Pick.scan xs b s).val : ℤ) ∧ v 21 = 0 ∧
        Input (view u d m) d b p v) := by
  simp only [wordsAt_cons, wordsAt_nil, and_true] at args
  exact scan_intrinsic sep hx hs ⟨resident_of_header header, args.1, args.2.1, args.2.2⟩

/-- Word-level entry for a single candidate, exposing all three
answers and retaining every word of the input. -/
theorem pair_release (sep : Apart d m pairWrites)
    (header : WordsAt u 200 [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m])
    (args : WordsAt u 205 [↑n, ↑(Pick.N n), ↑(power n i), p.num, p.den])
    (hx : ∀ j, Represents (view u d m j) (xs j)) (hs : Represents p s) :
    Runs (pairWindow (view u d m) d p n i) pair u (visitsCost xs s n i) pairWrites
      (fun v => v 33 = ((Pick.lowerCut xs s n i).val : ℤ) ∧
        v 20 = ((Pick.upperCut xs s n i).val : ℤ) ∧ v 34 = (Pick.gap xs s n i : ℤ) ∧
        PairInput (view u d m) d p n i v) := by
  simp only [wordsAt_cons, wordsAt_nil, and_true] at args
  obtain ⟨rank, dy, pow, sn, sd⟩ := args
  have input : PairInput (view u d m) d p n i u :=
    ⟨resident_of_header header, rank, dy, pow, sn, sd⟩
  exact (pair_intrinsic sep hx hs input).result fun _ _ out =>
    ⟨out.1.lo, out.1.hi, out.1.gap, out.2⟩

/-- The two cuts are the ranks of the actual projected suffix. The
geometric interpretation needs only exact original squared GS data. -/
theorem projected_run {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : (Fin m → ℝ) →ₗ[ℝ] E) (h : ℕ)
    {words : Fin (m-h) → Fraction} (geom : ∀ j, (xs j : ℝ) = ShortRank.gsSquared B j)
    (sep : Apart d (m-h) pairWrites)
    (hx : ∀ j, Represents (words j) (Pick.suffixData xs h j))
    (hs : Represents p s) (input : PairInput words d p n i u) :
    let C := Pick.suffix B h
    let r := Real.sqrt s
    let ys := Pick.suffixData xs h
    Runs (pairWindow words d p n i) pair u (visitsCost ys s n i) pairWrites
      (fun v => Output ys s n i v ∧ v 33 = (Pick.k C (Pick.r r n i) : ℤ) ∧
        v 20 = (Pick.k C (Pick.upper r n i) : ℤ) ∧
        v 34 = (Pick.rankGap C r n i : ℤ) ∧ PairInput words d p n i v) := by
  intro C r ys
  have data := Pick.suffixData_exact B xs geom h
  have sq : (s : ℝ) = r^2 := (Real.sq_sqrt (by exact_mod_cast hs.nonneg : (0:ℝ) ≤ s)).symm
  apply (pair_intrinsic sep hx hs input).result
  rintro v _ ⟨out, keep⟩
  refine ⟨out, ?_, ?_, ?_, keep⟩
  · rw [out.lo, Pick.lowerCut_eq _ _ _ data sq]
    rfl
  · rw [out.hi, Pick.upperCut_eq _ _ _ data sq]
    rfl
  · rw [out.gap, Pick.gap_eq_rankGap _ _ _ data sq]

#print axioms scan
#print axioms pair
#print axioms cachePair
#print axioms scan_release
#print axioms pair_release
#print axioms projected_run
#print axioms scan_trace
#print axioms pair_trace
#print axioms uniform_placed
#print axioms prepared_placed
#print axioms dirty_pair

end CVPRelease.PickScan
