import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseMeter
import ExactCVP.ReleaseTileRowsMeter
import ExactCVP.ReleaseTileRowsHash

/-!
# Integer row counts for the selected rectangles

* `row_counts` identifies the two independently deduplicated lengths and
  the raw length for any seed. Neither endpoint needs to occur.
* `Matched.chosen_bijOn`, `Matched.fiber_counts` and
  `Matched.sum_schedule_length` apply to any complete, duplicate-free
  stream of ordered matches of one draw. The version
  `Matched.sum_reference_schedule_length` uses the reference fibers.
* `hashPairs` computes the stream by a binary bucket join.
  `hashPairs_matched` discharges the stream contract in the input basis.
  `hashPairs_columns_matched` supports a different coordinate equivalence.
* `hash_counts` accepts the draw dimension obtained from the list length.
  `hashGate_iff` relates the executable cutoff to the price of this draw.
* `hash_schedule_length_dedup` handles repeated inputs in either list
  by using the distinct integer rows on all three sides.

Only the proofs use geometric coordinates and reference pair enumeration.
The programs make no claim about RAM costs or workspace.
-/

namespace CVPRelease.TileRows

open Spec Twice CVP.ListCard Finset
open CVP.Parameters (Schedule block)
open CVP.Recombination (Draw)

variable {m n k : ℕ} {B : Basis m n} {t t₁ t₂ : Fin m → ℚ}
  {h : Coeff n} {xs ys : List (Coeff n)}

/-- Run the integer count test in the original input basis. The common
matrix and offset are explicit inputs. -/
def hashGate (c : Schedule) (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (xs ys : List (Coeff n)) (φ : Draw k n) : Bool :=
  gate c (prepare B t t₁ t₂) h xs.length ys.length (hashPairs φ xs)

open scoped Classical

/-- All three counts for a key actually returned by the binary join. -/
theorem hash_row_counts (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (h : Coeff n) (nx : xs.Nodup) (φ : Draw k n) {d : Coeff n}
    (hd : d ∈ chosen (hashPairs φ xs)) :
    let U := residuals B (shifted B t₁ h) xs
    let C := prepare B t t₁ t₂
    let ps := selectPairs (hashPairs φ xs) d
    let i := keyTag B t₁ h d
    (CVP.Recombination.W (groupOf B) U i).card = (keepRows (C.midRow h) ps).length ∧
    (CVP.Recombination.Z (groupOf B) U i).card = (keepRows C.diffRow ps).length ∧
    (CVP.Recombination.group (groupOf B) U i).card = ps.length :=
  (hashPairs_matched φ t₁ h ind nx).fiber_counts place ind nx hd

/-- Exact sum of the scheduled lengths, with no stream, group-size or
nonemptiness hypotheses. -/
theorem hash_schedule_length (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (h : Coeff n) (nx : xs.Nodup) (ny : ys.Nodup)
    (φ : Draw (Nat.log 2 #(residuals B (shifted B t₁ h) xs)) n) :
    let C := prepare B t t₁ t₂
    let raw := hashPairs φ xs
    ((chosen raw).map fun d =>
      let ps := selectPairs raw d
      (Split.schedule (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length
        ys.length (2 ^ block n)).length).sum =
      Meter.blocks (coordinates B ind) (residuals B (shifted B t₁ h) xs)
        (residuals B (shifted B t₂ h) ys) φ :=
  (hashPairs_matched φ t₁ h ind nx).sum_schedule_length place ind ny

/-- The block charge alone needs no distinctness hypothesis when all
three tables are deduplicated. The join still emits every occurrence. -/
theorem hash_schedule_length_dedup (place : Placement t t₁ t₂)
    (ind : LinearIndependent ℚ B.col) (h : Coeff n) (xs ys : List (Coeff n))
    (φ : Draw (Nat.log 2 #(residuals B (shifted B t₁ h) xs)) n) :
    let C := prepare B t t₁ t₂
    let raw := hashPairs φ xs
    ((chosen raw).map fun d =>
      let ps := selectPairs raw d
      (Split.schedule (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length
        (keepRows (C.V' h) ys).length (2 ^ block n)).length).sum =
      Meter.blocks (coordinates B ind) (residuals B (shifted B t₁ h) xs)
        (residuals B (shifted B t₂ h) ys) φ := by
  have same : ∀ p, p ∈ hashPairs φ xs ↔ p ∈ hashPairs φ xs.dedup := by
    rintro ⟨a,b⟩
    simp only [hashPairs, mem_hashPairsWith, List.mem_dedup]
  have table : residuals B (shifted B t₁ h) xs.dedup = residuals B (shifted B t₁ h) xs := by
    ext x
    simp only [mem_residuals, List.mem_dedup]
  have ok := hashPairs_matched φ t₁ h ind (List.nodup_dedup xs)
  refine (tasks_eq_sum ..).symm.trans ?_
  rw [tasks_congr _ _ _ _ same, ok.tasks_eq_triples place ind, table, Meter.blocks, V_card B h place]

/-- For arbitrary coordinates the same schedule sum uses the integer
columns of the change of basis and the unchanged matrix and offset. -/
theorem hash_schedule_length_with (coord : groupOf B ≃+ Coeff n)
    {columns : Fin n → Coeff n} (cols : columns = basisColumns coord)
    (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (h : Coeff n) (nx : xs.Nodup) (ny : ys.Nodup)
    (φ : Draw (Nat.log 2 #(residuals B (shifted B t₁ h) xs)) n) :
    let C := prepare B t t₁ t₂
    let raw := hashPairsWith (recode columns) φ xs
    ((chosen raw).map fun d =>
      let ps := selectPairs raw d
      (Split.schedule (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length
        ys.length (2 ^ block n)).length).sum =
      Meter.blocks coord (residuals B (shifted B t₁ h) xs) (residuals B (shifted B t₂ h) ys) φ :=
  (hashPairs_columns_matched coord φ t₁ h nx cols).sum_schedule_length place ind ny

/-- Changing only the type-level description of the draw dimension
leaves the entire ordered stream unchanged. -/
theorem hashPairs_transport {l : ℕ} (e : k = l) (φ : Draw k n) (xs : List (Coeff n)) :
    hashPairs (e ▸ φ : Draw l n) xs = hashPairs φ xs := by
  subst l
  rfl

/-- The list-sized draw is the one used for both meter entries. The
transport changes only its index, without drawing another offset. -/
theorem hash_counts (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (h : Coeff n) (nx : xs.Nodup) (ny : ys.Nodup) (φ : Draw (Nat.log 2 xs.length) n) :
    let U := residuals B (shifted B t₁ h) xs
    let V := residuals B (shifted B t₂ h) ys
    let eq : Nat.log 2 xs.length = Nat.log 2 #U :=
      congrArg (Nat.log 2) (residuals_card_of_nodup B (shifted B t₁ h) ind nx).symm
    let ψ : Draw (Nat.log 2 #U) n := eq ▸ φ
    let raw := hashPairs φ xs
    raw.length = Truncate.pairCount (coordinates B ind) (origin (shifted B t₁ h)) U ψ ∧
    tasks (prepare B t t₁ t₂) h ys.length (2 ^ block n) raw =
      Meter.blocks (coordinates B ind) U V ψ := by
  intro U V eq ψ raw
  have ok : Matched B t₁ h xs (coordinates B ind) ψ raw := by
    dsimp only [raw]
    rw [← hashPairs_transport eq φ xs]
    exact hashPairs_matched ψ t₁ h ind nx
  exact ⟨ok.raw_length_eq_pairCount ind nx, ok.tasks_eq_blocks place ind ny⟩

/-- The deterministic cutoff agrees with the dense price on every draw.
This identity also holds at draw dimensions other than the scheduled one. -/
theorem Matched.gate_iff {coord : groupOf B ≃+ Coeff n} {φ : Draw k n} {raw : List (Pair n)}
    (ok : Matched B t₁ h xs coord φ raw) (place : Placement t t₁ t₂)
    (ind : LinearIndependent ℚ B.col) (nx : xs.Nodup) (ny : ys.Nodup) (c : Schedule) :
    let U := residuals B (shifted B t₁ h) xs
    let V := residuals B (shifted B t₂ h) ys
    gate c (prepare B t t₁ t₂) h xs.length ys.length raw = true ↔
      Truncate.drawPrice coord (origin (shifted B t₁ h)) U V (#U + #V) 1 (Meter.tile c n) φ ≤
        16 * Truncate.denseBudget c 2 n := by
  dsimp only
  rw [gate_eq, Meter.accept_iff, Meter.limit_eq, ok.raw_length_eq_pairCount ind nx,
    ok.tasks_eq_triples place ind, Truncate.drawPrice, Truncate.priceOfCounts, one_mul,
    residuals_card_of_nodup B _ ind nx, residuals_card_of_nodup B _ ind ny]

/-- The executable test needs only the input, the two coefficient lists,
the schedule and one draw. The geometric price is a specification. -/
theorem hashGate_iff (c : Schedule) (place : Placement t t₁ t₂)
    (ind : LinearIndependent ℚ B.col) (h : Coeff n) (nx : xs.Nodup) (ny : ys.Nodup)
    (φ : Draw k n) :
    let U := residuals B (shifted B t₁ h) xs
    let V := residuals B (shifted B t₂ h) ys
    hashGate c B t t₁ t₂ h xs ys φ = true ↔
      Truncate.drawPrice (coordinates B ind) (origin (shifted B t₁ h)) U V
        (#U + #V) 1 (Meter.tile c n) φ ≤ 16 * Truncate.denseBudget c 2 n :=
  (hashPairs_matched φ t₁ h ind nx).gate_iff place ind nx ny c

#print axioms hashGate
#print axioms hash_row_counts
#print axioms hash_schedule_length
#print axioms hash_schedule_length_dedup
#print axioms hash_schedule_length_with
#print axioms hashPairs_transport
#print axioms hash_counts
#print axioms Matched.gate_iff
#print axioms hashGate_iff

end CVPRelease.TileRows
