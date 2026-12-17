import ExactCVP.ReleaseFront
import ExactCVP.ReleaseCover
import ExactCVP.ReleaseRationalChart
import ExactCVP.ReleaseTableRowsBoundary

/-!
# One projected table on a uniform finite bit tape

* `build A t qSq n₀ j w R sample x` is the executable reference in column
  order. `rows` accepts an explicit order and `buildAt` uses `Cover.repetitions`.
  The current rank is the number of columns of A. The number of rows of A
  can be different, and the mark sampler may take zero bits.
* `tapeBits_eq`, `batches_law`, `batches_shape` and `caps` account for the
  whole experiment, including all side and group bits. `build_spec` describes
  selection among the actual roots. `rows_false` and `empty_mem_support`
  include the possibility of an empty result.
* `rows_law_coords` permits any feature equivalence. `rows_law` and
  `build_law` obtain coordinates from full column rank. `atom_probability`
  gives the exact finite count for every atom, without conditioning.
* `build_enumerates` and `normalizer_of_correct` use the returned order.
  The local `Suffix.Enumerates` predicate requires injectivity and exact range.
  `enumerate_iff_covered` identifies the event, and `rows_success` transfers
  the quantitative result under precisely the analytic premises of Cover.

The program uses natural and signed integer operations, finite lists, exact
rational arithmetic and the supplied bit sampler. All group decoding,
finite-set views, real scales, probabilities and choices of coordinates are
proof-only. The list deduplicator may perform quadratically many comparisons.
No machine cost or implementation of a sorting pass is asserted.
-/

namespace CVPRelease.TableRows

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.ListCard
open Front (Bits)
open scoped ENNReal

variable {p m B : ℕ}

/-- Full deterministic contract for the standard order. The minimum is
attained by an actual observation, with no external lower bound supplied. -/
theorem build_spec (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (qSq : ℚ)
    (n₀ j w R : ℕ) (sample : Bits B → Vec m) (x : Tape m j w B R) :
    let zs := raw (standardOrder m) j w R sample x
    let xs := build A t qSq n₀ j w R sample x
    xs.Nodup ∧ xs.Sublist zs ∧ xs.length ≤ R * 2^(m + 4*w) ∧
      ∀ z, z ∈ xs ↔ z ∈ zs ∧ ∃ y ∈ zs, (∀ u ∈ zs, score A t y ≤ score A t u) ∧
        score A t z ≤ score A t y + (n₀ : ℚ)^3 * qSq := by
  refine ⟨rows_nodup .., rows_sublist .., rows_length .., fun z => ?_⟩
  dsimp only [build]
  rw [mem_rows]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, hz⟩
    obtain ⟨⟨y, hy, rfl⟩, hmin⟩ := (minimum_eq_some ..).mp ha
    exact ⟨y, hy, hmin, hz⟩
  · rintro ⟨y, hy, hmin, hz⟩
    exact ⟨_, (minimum_eq_some ..).mpr ⟨⟨y, hy, rfl⟩, hmin⟩, hz⟩

section FullRank

variable {A : Matrix (Fin p) (Fin m) ℚ} (hA : LinearIndependent ℚ A.col)
    (t : Fin p → ℚ) {qSq : ℚ} {q : ℝ} (hsq : (qSq : ℝ) = q ^ 2)
    (n₀ j w : ℕ) (sample : Bits B → Vec m)

include hsq in
/-- The caller can set its confidence budget and use any feature coordinates
for the comparison law. The reader itself needs neither those coordinates
nor the real scale. -/
theorem buildAt_law (e : groupOf A ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ))
    (M : Maps (15 * 0) m) (k : ℕ) :
    (Poisson.uniform (Tape m j w B (Cover.repetitions m w k))).map
        (fun x => decoded (Front.coordinates hA) (buildAt A t qSq n₀ j w k sample x)) =
      Cover.tableLaw e M (Front.coordinates hA) (standardOrder m) (Front.target t) q n₀
        (Front.groups j) j w sample (Cover.repetitions m w k) :=
  rows_law_coords t hsq n₀ _ M j w _ sample e _ (Front.coordinates_point hA)

open scoped Classical in
include hsq in
/-- The probability of each table is its exact tape count times the mass of
one tape. The counting expression is a specification, never run by the reader. -/
theorem atom_probability (e : groupOf A ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ))
    (M : Maps (15 * 0) m) (order : Order m) (R : ℕ) (T : Finset (groupOf A)) :
    Cover.tableLaw e M (Front.coordinates hA) order (Front.target t) q n₀
        (Front.groups j) j w sample R T =
      ((Finset.univ.filter fun x : Tape m j w B R =>
        T = decoded (Front.coordinates hA) (rows A t qSq n₀ order j w R sample x)).card :
        ℝ≥0∞) * ((2 : ℝ≥0∞) ^ tapeBits m j w B R)⁻¹ := by
  rw [← rows_law_coords t hsq n₀ order M j w R sample e _ (Front.coordinates_point hA),
    PMF.map_apply, tsum_fintype]
  simp only [Poisson.uniform, PMF.ofFintype_apply, Tape, Front.Bits, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : T = decoded (Front.coordinates hA) (rows A t qSq n₀ order j w R sample x) <;>
    simp [he]

/-- The actual table on a successful tape gives a bijective indexing of the
desired projected set. Its length is exactly the cardinality of that set. -/
theorem build_enumerates (R : ℕ) (x : Tape m j w B R)
    (ok : decoded (Front.coordinates hA) (build A t qSq n₀ j w R sample x) =
      Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3)) :
    let xs := build A t qSq n₀ j w R sample x
    let T := Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3)
    Suffix.Enumerates T (fun i : Fin xs.length => (Front.coordinates hA).symm (row xs i)) ∧
      xs.length = T.card := by
  refine ⟨(rows_enumerate_iff hA t n₀ (standardOrder m) j w R sample x).mpr ok, ?_⟩
  exact (card_decoded _ (rows_nodup A t qSq n₀ (standardOrder m) j w R sample x)).symm.trans
    (congrArg Finset.card ok)

end FullRank

-- The executable boundary.
#print axioms Front.execute
#print axioms Cover.repetitions
#print axioms standardOrder
#print axioms tapeBits
#print axioms raw
#print axioms distinct
#print axioms score
#print axioms margin
#print axioms minimum
#print axioms select
#print axioms rows
#print axioms build
#print axioms buildAt
#print axioms row

-- The deterministic and distributional specifications.
#print axioms build_spec
#print axioms rows_law_coords
#print axioms rows_law
#print axioms build_law
#print axioms buildAt_law
#print axioms atom_probability
#print axioms mem_support_iff
#print axioms empty_mem_support
#print axioms build_enumerates
#print axioms enumerate_iff_covered
#print axioms normalizer_of_correct
#print axioms rows_success

end CVPRelease.TableRows
