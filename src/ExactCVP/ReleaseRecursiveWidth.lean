import ExactCVP.ReleaseRecursive
import ExactCVP.ReleaseLevelBits
import ExactCVP.ReleaseForestBound
import ExactCVP.ReleaseScheduledSpine
import ExactCVP.ReleaseRecursiveWidthBoundary

/-!
# Hard arithmetic width on the entire support of the recursive constructor

For ambient dimension `p`, original rank budget `n` and field width `W`,
write `P = ProjectionBits.poly p n W` and `V = W + P + (n+1)*(5*n+4)`.
One emission adds at most `LevelBits.chainGrowth p n W V n (n^3)` bits
to the magnitude of a coefficient. The initial zero vector needs none.
The rank after the first cut bounds the number of additions.

* `release` specializes to an initial matrix of rank `n`. `build_bounds`,
  `build_width` and `from_input` also allow fewer columns than the budget.
  `width_le_polynomial` gives the bound `72*(p+n+W+1)^11` independent of the
  confidence parameter and every random choice.
* `selected_draw` follows both segments of the integer-series tape.
  `forest_bounds` covers all marks and raw observations before selection.
* `build_support_iff` characterizes support by actual finite tape sequences.
  `all_paths` bounds all such sequences, including their cumulative bit
  counts. `PathBounds.total_le` separates the exponential and polynomial
  factors. `build_length` needs no geometric or width hypotheses.
* `empty_mem_support_iff` shows precisely when the empty output occurs.
  `empty_child` and `repeated_suffix` check the two reader branches.

These are bounds on coefficients, tape lengths and list sizes. They give
no execution-time guarantee for building the tables.
-/

namespace CVPRelease.RecursiveWidth

open CVP.IntegerAveraging RecPlan CVPBase.Encoding

/-- The public rank-`n` guarantee. A single magnitude budget works for
every confidence parameter, supported table, row occurrence and index.
The length and total fair-bit bounds keep the post-cut dimension `r`. -/
theorem release {p n W : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p n} {t : Fin p → ℚ} {v : ℚ}
    (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col) (red : Projector.Reduced A)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hV : Spine.Fits W v) :
    let r := n-(Projector.step A v n).cut.val
    let U := width p n W
    U ≤ 72 * (p+n+W+1)^11 ∧
    ∀ b, ∀ ys ∈ (build fair n b A t v).support,
      ys.length ≤ rowCap n b r ∧ ys.Nodup ∧
      (∀ y ∈ ys, ∀ j, (y j).natAbs.size ≤ U ∧ (y j).natAbs < 2^U) ∧
      (∀ i : Fin ys.length, LevelBits.suffixWidth (TableRows.row ys i) ≤ U) ∧
      (encode (ys.flatMap List.ofFn)).length ≤ rowCap n b r * (r * (2*U+2)) ∧
      (∃ ts, Path n b (n+1) A t v ys ts) ∧
      ∀ ts, Path n b (n+1) A t v ys ts →
        ts.length ≤ r ∧ bitCount ts ≤ 2 * forestBits p n W b r ∧
          ∀ y ∈ ys, ∀ j, (y j).natAbs.size ≤ ts.length * increment p n W := by
  intro r U
  refine ⟨width_le_polynomial .., ?_⟩
  intro b ys hys
  have bound := build_bounds ok le_rfl hA red hv ha ht hV hys
  refine ⟨bound.length, bound.nodup, fun y hy j =>
    ⟨(bound.fits y hy).size j, bound.fits y hy j⟩,
    fun i => LevelBits.suffixWidth_le_iff.mpr (bound.row i),
    bound.payload, build_support_iff.mp hys, ?_⟩
  intro ts path
  have chain := all_paths ok le_rfl hA red hv ha ht hV path
  exact ⟨chain.calls, chain.total, fun y hy => (chain.table.fits y hy).size⟩

-- Executable budgets and readers.
#print axioms varianceAt
#print axioms varianceCap
#print axioms fieldCap
#print axioms increment
#print axioms width
#print axioms polynomial
#print axioms markBits
#print axioms rowCap
#print axioms forestBits
#print axioms depth
#print axioms mark
#print axioms request
#print axioms onTape
#print axioms Tape
#print axioms bitCount
#print axioms inputWidth
#print axioms Projector.step
#print axioms Projector.image
#print axioms RationalReader.width
#print axioms IntegerReverse.program
#print axioms IntegerTable.program
#print axioms SeriesReader.reader
#print axioms SeriesRows.prepare
#print axioms AuxReader.erase
#print axioms TableRows.buildAt
#print axioms RecPlan.emit
#print axioms RecPlan.grow
#print axioms RecPlan.build

-- Invariants, support and numerical specifications.
#print axioms suffixBasis_eq_image
#print axioms start
#print axioms project
#print axioms pad_le
#print axioms depth_le
#print axioms variance_growth_le
#print axioms fieldCap_diagonal
#print axioms fieldCap_le
#print axioms increment_le
#print axioms width_le_polynomial
#print axioms initial_fit
#print axioms variance_succ
#print axioms index_le
#print axioms successor_fit
#print axioms window_fit
#print axioms window_pos
#print axioms level_le
#print axioms markBits_mono
#print axioms selected_draw
#print axioms prepare_bounds
#print axioms ReaderBounds
#print axioms raw_bounds
#print axioms erase_bounds
#print axioms rowCap_eq
#print axioms rowCap_pos
#print axioms rowCap_mono
#print axioms length_bits
#print axioms forestBits_mono
#print axioms TableBounds
#print axioms TableBounds.mono
#print axioms TableBounds.row
#print axioms emit_eq
#print axioms emit_support
#print axioms request_eq
#print axioms mark_bounds
#print axioms forest_bounds
#print axioms bitCount_append
#print axioms Path
#print axioms Path.support
#print axioms path_of_support
#print axioms grow_support_iff
#print axioms build_support_iff
#print axioms double_rowCap
#print axioms double_forestBits
#print axioms PathBounds
#print axioms PathBounds.rank
#print axioms path_bounds
#print axioms all_paths
#print axioms grow_bounds
#print axioms payload_length
#print axioms TableBounds.payload
#print axioms build_rank_bounds
#print axioms build_bounds
#print axioms build_width
#print axioms build_polynomial
#print axioms inputWidth_le_iff
#print axioms from_input
#print axioms build_length
#print axioms build_tapes
#print axioms record_bits_le
#print axioms PathBounds.total_le
#print axioms release

-- Boundary cases.
#print axioms full_cut
#print axioms zero_columns
#print axioms exhausted
#print axioms false_tape
#print axioms empty_mem_support_iff
#print axioms erase_empty
#print axioms empty_child
#print axioms repeated_suffix
#print axioms singleton_bits
#print axioms adjacent_cuts
#print axioms failed_path

end CVPRelease.RecursiveWidth
