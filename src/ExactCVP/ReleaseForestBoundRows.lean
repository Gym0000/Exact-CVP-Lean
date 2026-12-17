import ExactCVP.ReleaseForestBoundFront

/-!
# Projected observations, selected rows and recursive use

The projected tree has shear rank zero. The mark width B, tree parameter w,
routing depth j and confidence parameter k are independent. Filtering and
deduplicating the ordered emissions retain a sublist, including when it is
empty. An in-bounds index then supplies a suffix to the next reverse draw.
-/

namespace CVPRelease.ForestBound

open CVP CVP.IntegerAveraging CVP.PairStream CVP.BinaryFiber
open Front (Bits)

variable {p m B W : ℕ} {sample : Bits B → Vec m}

/-- Deterministic bounds on every batch before the pairing passes. -/
theorem batches (j w R : ℕ) (hs : ∀ seed, Fits W (sample seed))
    (x : TableRows.Tape m j w B R) :
    ∀ xs ∈ TableRows.batches j w R sample x, BatchFits W xs := by
  intro xs hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact readHistory (d := 0) (m := m) (sample := fun _ => sample) j w R (fun _ => hs) x r hr

/-- The actual per-batch state and edge invariant, for any column order.
The unique empty matrix contributes no bits. The two caps are equal here. -/
theorem projected_invariant (order : TableRows.Order m) (j w R : ℕ)
    (hs : ∀ seed, Fits W (sample seed)) (x : TableRows.Tape m j w B R)
    (M : Maps (15 * 0) m) :
    ∀ xs ∈ TableRows.batches j w R sample x,
      LimitedFits W (IntegerTree.rules
        (Front.key (d := 0) (m := m) (fun z i => z (order.invFun i)) order.toFun M))
        (2 ^ (m + 4*w)) (2 ^ (m + 4*w)) initial xs := by
  intro xs hx
  exact capped_invariant _ _ _ (batches j w R hs x xs hx)

/-- All raw occurrences fit before the table computes any scores. -/
theorem raw (order : TableRows.Order m) (j w R : ℕ) (hs : ∀ seed, Fits W (sample seed))
    (x : TableRows.Tape m j w B R) :
    ∀ z ∈ TableRows.raw order j w R sample x, Fits W z :=
  matrixRoots (d := 0) (m := m) (sample := fun _ => sample) order j m w R (fun _ => hs) x

variable (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (qSq : ℚ) (n₀ : ℕ)

/-- No rank, score, sign, nonemptiness or coverage premise is needed. -/
theorem rows (order : TableRows.Order m) (j w R : ℕ) (hs : ∀ seed, Fits W (sample seed))
    (x : TableRows.Tape m j w B R) :
    ∀ z ∈ TableRows.rows A t qSq n₀ order j w R sample x, Fits W z := by
  intro z hz
  exact raw order j w R hs x z ((TableRows.rows_sublist ..).subset hz)

theorem build (j w R : ℕ) (hs : ∀ seed, Fits W (sample seed)) (x : TableRows.Tape m j w B R) :
    ∀ z ∈ TableRows.build A t qSq n₀ j w R sample x, Fits W z :=
  rows A t qSq n₀ (TableRows.standardOrder m) j w R hs x

/-- Actual confidence-budget execution, including every intermediate match
before scoring, and every selected row in the order returned. -/
theorem buildAt_invariant (j w k : ℕ) (hs : ∀ seed, Fits W (sample seed))
    (x : TableRows.Tape m j w B (Cover.repetitions m w k)) :
    let order := TableRows.standardOrder m
    let h := Front.readHistory (d := 0) (m := m) j w (Cover.repetitions m w k)
      (fun _ => sample) x
    ForestFits W (d := 0) (m := m) (fun z i => z (order.invFun i)) order.toFun m w h ∧
      ∀ z ∈ TableRows.buildAt A t qSq n₀ j w k sample x, Fits W z :=
  ⟨matrixRoots_invariant (d := 0) (m := m) (sample := fun _ => sample)
    (TableRows.standardOrder m) j m w _ (fun _ => hs) x, build A t qSq n₀ j w _ hs x⟩

theorem buildAt (j w k : ℕ) (hs : ∀ seed, Fits W (sample seed))
    (x : TableRows.Tape m j w B (Cover.repetitions m w k)) :
    ∀ z ∈ TableRows.buildAt A t qSq n₀ j w k sample x, Fits W z :=
  (buildAt_invariant A t qSq n₀ j w k hs x).2

/-- An indexed consumer need only supply a valid index into this particular
result. The statement remains valid when there are no such indices. -/
theorem buildAt_row (j w k : ℕ) (hs : ∀ seed, Fits W (sample seed))
    (x : TableRows.Tape m j w B (Cover.repetitions m w k)) :
    let ys := TableRows.buildAt A t qSq n₀ j w k sample x
    ∀ i : Fin ys.length, Fits W (TableRows.row ys i) :=
  fun i => buildAt A t qSq n₀ j w k hs x _ (List.get_mem _ i)

/-- A bound in the precise form expected by `RowGrowth.integer_leaf`. -/
theorem buildAt_covered (j w k : ℕ) (hs : ∀ seed, Fits W (sample seed))
    (x : TableRows.Tape m j w B (Cover.repetitions m w k)) :
    let ys := TableRows.buildAt A t qSq n₀ j w k sample x
    ∀ i : Fin ys.length, AffineGrowth.Covered (TableRows.row ys i) ((2 : ℚ) ^ W) :=
  fun i => (buildAt_row A t qSq n₀ j w k hs x i).covered

section Recursion

open CVPBase RationalChart GDD.Sampling

variable {n d r l u h b : ℕ}

/-- Feed an actual returned row to the next integer leaf. The only increase
in the exponent is the one from the reverse draw and shear in RowGrowth.
The outer and inner tapes may be chosen arbitrarily, including timeouts. -/
theorem integer_leaf_of_buildAt
    (P : Spec.Basis p (15*d+r-l)) (v : Fin p → ℚ) (qSq : ℚ) (n₀ j w k : ℕ)
    {f : Bits B → Vec (15*d+r-l)} (hf : ∀ seed, Fits W (f seed))
    (tape : TableRows.Tape (15*d+r-l) j w B (Cover.repetitions (15*d+r-l) w k))
    (M : Maps (15*d) r) (A : Spec.Basis n (15*d+r)) (J : ℕ)
    (hl : l ≤ 15*d+r) (t : Fin n → ℚ)
    (ht : ∀ i : Fin l, |gsCoordinate (levelMatrix A M J) (i.castLE hl) t| ≤ 2^h)
    (hc : ∀ i : Fin l, ∀ j, i.castLE hl < j →
      |gsCoeff (levelMatrix A M J) (i.castLE hl) j| ≤ 2^h)
    (q : Fin l → ℚ) (hq : ∀ i, 0 < q i) (hw : ∀ i, ScalarBounds.ratBits (q i) ≤ b)
    (hu : 1 ≤ u) (hr : ∀ i, (scalarRadius (scalarCeilWidth (q i))
      (scalarBudgetT (1/2^u)) : ℚ) ≤ 2^h)
    (x : Scalar.Tape (IntegerReverse.tapeBits l b u)) :
    let ys := TableRows.buildAt P v qSq n₀ j w k f tape
    ∀ i : Fin ys.length,
      let y := TableRows.row ys i
      let z := IntegerReverse.program b u q (levelCenter A M J hl t y) x
      AffineGrowth.Covered (Shear.applyT M J (ChartBasis.concat (15*d+r) z y))
        ((2 : ℚ) ^ (W + (15*d+r+2+h)*l + J + (15*d+r))) := by
  intro ys i
  exact RowGrowth.integer_leaf M A J hl t (TableRows.row ys i)
    (buildAt_covered P v qSq n₀ j w k hf tape i) ht hc q hq hw hu hr x

end Recursion

#print axioms batches
#print axioms projected_invariant
#print axioms raw
#print axioms rows
#print axioms build
#print axioms buildAt_invariant
#print axioms buildAt
#print axioms buildAt_row
#print axioms buildAt_covered
#print axioms integer_leaf_of_buildAt

end CVPRelease.ForestBound
