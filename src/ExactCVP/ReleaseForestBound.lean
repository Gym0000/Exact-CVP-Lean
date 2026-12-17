import ExactCVP.ReleaseTableRows
import ExactCVP.ReleaseFront
import ExactCVP.ReleaseRowGrowth
import ExactCVP.ReleaseForestBoundRows
import ExactCVP.ReleaseForestBoundStop
import ExactCVP.ReleaseForestBoundBoundary

/-!
# Deterministic growth through the online averaging forest

* `Fits W` means that each coefficient has magnitude strictly below `2^W`.
  Every `PairFits` bounds both operands, the sum at width `W+1` and the
  midpoint at width `W`. The bounds hold for signed integer division.
* `limited_fits` starts from any live tree. `capped_bounds` starts from the
  empty tree and requires the bound only on consumed records. `consumed_iff`
  characterizes the cutoff, even inside a multi-edge final burst.
* `LimitedFits.live` and `LimitedFits.steps` expose the prefix states and
  clipped steps. `Visit.start` and `Visit.next` follow the actual middle
  transitions. `LimitedFits.middle_bounds` applies even to a match that
  never contributes to a root. `Visit.next_store` works with Front's
  executable store. All these facts use PairStream's own recursion.
* `loop_eq_capped` identifies the axiom-free executable loop with the
  online cap. `stopped_eq` and `stopped_fits` give the exact consumed
  count, ordered edges and live final dictionaries of `stopped`.
* `execute_bounds` and `matrixRoots_bounds` quantify over every matrix and
  bit seed, without a success or accuracy condition. `runForest_of_consumed`
  works on arbitrary supplied histories.
* `buildAt_invariant` covers all the projected trees. `buildAt_bounds`
  bounds raw observations and selected rows. `integer_leaf_of_buildAt`
  uses a returned row directly in the next reverse draw.

Only coefficient magnitudes and their pre-division sums are at issue.
Key arithmetic, scoring and machine costs are separate questions.
-/

namespace CVPRelease.ForestBound

open CVP CVP.IntegerAveraging CVP.PairStream

variable {n N W d m p B : ℕ}

/-- A direct numerical interface at an arbitrary middle operation of an
inspected record. Its remaining path determines the actual combine level. -/
theorem LimitedFits.middle_bounds {T C : ℕ} {key : ℕ → Vec n → Vec n}
    {s : Tree N (Vec n) (Vec n)} {xs pre post : Cover.Batch N n}
    {a : Record N (Vec n)} (h : LimitedFits W (IntegerTree.rules key) T C s xs)
    (eq : xs = pre ++ a :: post)
    (hi : pre.length < (limited (IntegerTree.rules key) T C s xs).1)
    {d tail z t}
    (v : Visit (IntegerTree.rules key) a.rootDigit a.inner a.value
      (run (push (IntegerTree.rules key) id) s pre).1.slots (d :: tail) z t) :
    let R := IntegerTree.rules key
    let op := keyed middleStep t (enter R a.rootDigit d tail z)
    ∀ e ∈ op.2, ∀ i, (e.2.1 i + e.2.2 i).natAbs.size ≤ W + 1 ∧
      (R.combine (tail.length + 1) e.2.1 e.2.2 i).natAbs < 2 ^ W := by
  intro R op e he i
  have edge := ((h.steps pre a post eq hi).2.2.climb.middle v).2 e he
  exact ⟨edge.sum_size i, edge.average i⟩

/-- Two independent cutoffs, arbitrary routes and multiplicities. No
condition is placed on the unconsumed suffix. -/
theorem capped_bounds (key : ℕ → Vec n → Vec n) (T C : ℕ) (xs : Cover.Batch N n)
    (hx : ∀ a ∈ xs.take (limited (IntegerTree.rules key) T C initial xs).1,
      ∀ i, (a.value i).natAbs < 2 ^ W) :
    let R := IntegerTree.rules key
    let out := limited R T C initial xs
    let zs := PairStream.capped R T C xs
    LimitedFits W R T C initial xs ∧ out.1 ≤ min T xs.length ∧ zs.length ≤ C ∧
      (∀ e ∈ out.2, ∀ i, (e.2.1 i + e.2.2 i).natAbs.size ≤ W + 1 ∧
        (emit R e i).natAbs < 2 ^ W) ∧
      ∀ z ∈ zs, ∀ i, (z i).natAbs < 2 ^ W := by
  have inv := limited_fits (W := W) key T C live_initial (xs := xs) hx
  have count := limited_bounds (IntegerTree.rules key) T C initial xs
  refine ⟨inv, count.1, ?_, ?_, inv.outputs⟩
  · rw [PairStream.capped, List.length_map]
    exact count.2.1
  · intro e he i
    exact ⟨(inv.edges e he).sum_size i, (inv.edges e he).average i⟩

/-- Specialization to the circular key, still using the clipped online
root with all opposite-side occurrences. -/
theorem circle_capped {G : Type*} [AddCommGroup G]
    (e : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : BinaryFiber.Maps (15*d) m)
    (b : G ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (T C : ℕ) {xs : Cover.Batch N n} (hx : BatchFits W xs) :
    LimitedFits W (CircleTree.rules e M b order) T C initial xs ∧
      ∀ z ∈ PairStream.capped (CircleTree.rules e M b order) T C xs, Fits W z :=
  ⟨capped_invariant _ T C hx, capped _ T C hx⟩

/-- All-tape front-end specification, with the full history and the list
length counted before any deduplication. -/
theorem execute_bounds (split : Front.Split d m n) (order : Front.Order d m n)
    (k a₀ w R : ℕ) (sample : Front.Sampler d m n B)
    (hs : ∀ M seed i, (sample M seed i).natAbs < 2 ^ W)
    (x : Front.Bits (Front.totalBits d m n k w B R)) :
    let zs := Front.execute split order k a₀ w R sample x
    ForestFits W split order a₀ w (Front.readHistory k w R sample x) ∧
      zs.length ≤ R * 2 ^ (a₀ + 19*d + 4*w) ∧
      ∀ z ∈ zs, ∀ i, (z i).natAbs < 2 ^ W := by
  have h := execute_invariant (sample := sample) (W := W) split order k a₀ w R hs x
  exact ⟨h, Front.execute_length .., h.roots⟩

theorem matrixRoots_bounds (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (k a₀ w R : ℕ)
    (sample : Front.Sampler d m n B) (hs : ∀ M seed i, (sample M seed i).natAbs < 2 ^ W)
    (x : Front.Bits (Front.totalBits d m n k w B R)) :
    let zs := Front.matrixRoots order k a₀ w R sample x
    ForestFits W (fun z i => z (order.invFun i)) order.toFun a₀ w
        (Front.readHistory k w R sample x) ∧
      zs.length ≤ R * 2 ^ (a₀ + 19*d + 4*w) ∧
      ∀ z ∈ zs, ∀ i, (z i).natAbs < 2 ^ W :=
  execute_bounds _ _ k a₀ w R sample hs x

/-- The projected table with its actual repetition count, including raw
duplicates and an indexed guarantee on every retained row. -/
theorem buildAt_bounds (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (qSq : ℚ)
    (n₀ j w k : ℕ) (sample : Front.Bits B → Vec m)
    (hs : ∀ seed i, (sample seed i).natAbs < 2 ^ W)
    (x : TableRows.Tape m j w B (Cover.repetitions m w k)) :
    let R := Cover.repetitions m w k
    let zs := TableRows.raw (TableRows.standardOrder m) j w R sample x
    let ys := TableRows.buildAt A t qSq n₀ j w k sample x
    ys.Sublist zs ∧ zs.length ≤ R * 2 ^ (m + 4*w) ∧
      (∀ z ∈ zs, ∀ i, (z i).natAbs < 2 ^ W) ∧
      (∀ y ∈ ys, ∀ i, (y i).natAbs < 2 ^ W) ∧
      ∀ r : Fin ys.length, ∀ i, (TableRows.row ys r i).natAbs.size ≤ W := by
  have h : ∀ seed, Fits W (sample seed) := hs
  exact ⟨TableRows.rows_sublist A t qSq n₀ (TableRows.standardOrder m) j w _ sample x,
    TableRows.raw_length .., raw _ j w _ h x, buildAt A t qSq n₀ j w k h x,
    fun r => (buildAt_row A t qSq n₀ j w k h x r).size⟩

-- The supplied stream's recursive definitions use propext. The executable
-- Front loop, its stopped observer and the finite readers are axiom-free.
#print axioms stopped
#print axioms IntegerAveraging.midpoint
#print axioms IntegerTree.rules
#print axioms PairStream.keyed
#print axioms PairStream.climb
#print axioms PairStream.push
#print axioms PairStream.limited
#print axioms PairStream.capped
#print axioms Front.store
#print axioms Front.ascend
#print axioms Front.advance
#print axioms Front.loop
#print axioms Front.runTree
#print axioms Front.runForest
#print axioms Front.readHistory
#print axioms Front.execute
#print axioms Front.matrixRoots
#print axioms TableRows.raw
#print axioms TableRows.rows
#print axioms TableRows.buildAt
#print axioms TableRows.row
#print axioms IntegerReverse.program
#print axioms ChartBasis.concat
#print axioms Shear.applyT

-- Numerical specifications and the recursive consumer.
#print axioms LimitedFits.middle_bounds
#print axioms capped_bounds
#print axioms circle_capped
#print axioms execute_bounds
#print axioms matrixRoots_bounds
#print axioms buildAt_bounds
#print axioms integer_leaf_of_buildAt

end CVPRelease.ForestBound
