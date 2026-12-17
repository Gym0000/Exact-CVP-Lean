import ExactCVP.ReleaseTileRowsKeys

/-!
# Exact charges for the selected rectangles

The executable counter uses the two integer projections of each raw
fiber and rounds all three sides separately. The proof relates this
arithmetic to the length of the actual block schedule, then reindexes the
sum by the selected quotient labels of the very same draw.
-/

namespace CVPRelease.TileRows

open Spec Twice CVP.FixedMoves CVP.ListCard Finset
open CVP.Parameters (Schedule block)
open CVP.Recombination (Draw group triples selected lookup_count)
open CVP.BlockSearch (blocks)

variable {m n k : ℕ}

/-- Count one rectangle without constructing its list of block indices. -/
def rectangleCount (C : Cleared m n) (h : Coeff n) (w T : ℕ) (ps : List (Pair n)) : ℕ :=
  blocks (keepRows (C.midRow h) ps).length T * blocks (keepRows C.diffRow ps).length T *
    blocks w T

theorem rectangleCount_eq (C : Cleared m n) (h : Coeff n) (w T : ℕ) (ps : List (Pair n)) :
    rectangleCount C h w T ps =
      (Split.schedule (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length
        w T).length :=
  (Split.schedule_length ..).symm

theorem blocks_zero (T : ℕ) : blocks 0 T = 0 := by
  cases T with
  | zero => rfl
  | succ t =>
    simp only [blocks, zero_add, Nat.add_sub_cancel]
    exact Nat.div_eq_of_lt (Nat.lt_succ_self t)

theorem rectangleCount_empty (C : Cleared m n) (h : Coeff n) (w T : ℕ) :
    rectangleCount C h w T [] = 0 := by
  simp only [rectangleCount, keepRows, List.foldr_nil, List.length_nil, blocks_zero, zero_mul]

theorem rectangleCount_zero_width (C : Cleared m n) (h : Coeff n) (T : ℕ)
    (ps : List (Pair n)) : rectangleCount C h 0 T ps = 0 := by
  rw [rectangleCount, blocks_zero, mul_zero]

/-- Count all tasks by scanning the occupied keys of the raw stream.
No block indices, real vectors or quotient labels are computed. -/
def tasks (C : Cleared m n) (h : Coeff n) (w T : ℕ) (raw : List (Pair n)) : ℕ :=
  ((chosen raw).map fun d => rectangleCount C h w T (selectPairs raw d)).foldr (· + ·) 0

theorem tasks_eq_sum (C : Cleared m n) (h : Coeff n) (w T : ℕ) (raw : List (Pair n)) :
    tasks C h w T raw = ((chosen raw).map fun d =>
      let ps := selectPairs raw d
      (Split.schedule (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length
        w T).length).sum := by
  simp only [tasks, ← List.sum_eq_foldr, rectangleCount_eq]

/-- Only the support of the matched stream affects the block count.
Changing pair multiplicities can still change the separate pair charge. -/
theorem tasks_congr (C : Cleared m n) (h : Coeff n) (w T : ℕ)
    {ps qs : List (Pair n)} (same : ∀ p, p ∈ ps ↔ p ∈ qs) :
    tasks C h w T ps = tasks C h w T qs := by
  have keys : (chosen ps).toFinset = (chosen qs).toFinset := by
    ext d
    simp only [List.mem_toFinset, mem_chosen, same]
  simp only [tasks, ← List.sum_eq_foldr]
  rw [← List.sum_toFinset _ (chosen_nodup ps), ← List.sum_toFinset _ (chosen_nodup qs)]
  refine Finset.sum_congr keys fun d _ => ?_
  have fiber : ∀ p, p ∈ selectPairs ps d ↔ p ∈ selectPairs qs d := by
    intro p
    rw [mem_selectPairs, mem_selectPairs, same]
  rw [rectangleCount, rectangleCount, kept_length_eq _ fiber, kept_length_eq _ fiber]

/-- The pair cutoff can fire before constructing any row tables. -/
def gate (c : Schedule) (C : Cleared m n) (h : Coeff n) (u v : ℕ)
    (raw : List (Pair n)) : Bool :=
  if Meter.admitPairs c n u v raw.length then
    Meter.accept c n u v raw.length (tasks C h v (Nat.pow 2 (block n)) raw)
  else false

theorem gate_eq (c : Schedule) (C : Cleared m n) (h : Coeff n) (u v : ℕ)
    (raw : List (Pair n)) :
    gate c C h u v raw = Meter.accept c n u v raw.length (tasks C h v (2 ^ block n) raw) := by
  unfold gate Meter.accept
  split <;> simp_all

variable {B : Basis m n} {t t₁ t₂ : Fin m → ℚ} {h : Coeff n}
  {xs ys : List (Coeff n)} {coord : groupOf B ≃+ Coeff n} {raw : List (Pair n)}

open scoped Classical

/-- Exact charge of a reference group for any block side. -/
theorem schedule_length_eq_triples (place : Placement t t₁ t₂)
    (ind : LinearIndependent ℚ B.col) (h : Coeff n) (xs : List (Coeff n))
    (a a' : Coeff n) (w T : ℕ) :
    let C := prepare B t t₁ t₂
    let ps := pairs xs (label a a')
    (Split.schedule (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length
      w T).length =
      triples (groupOf B) (residuals B (shifted B t₁ h) xs) T w (groupTag B t₁ h a a') := by
  dsimp only
  rw [Split.schedule_length, triples, W_card B h place ind, Z_card B h t t₁ t₂ ind]

/-- The origin of the shifted translate works even for a list that has
several coefficients of the same parity. -/
theorem translated (B : Basis m n) (s : Fin m → ℚ) (xs : List (Coeff n)) :
    ∀ x ∈ residuals B s xs, x - origin s ∈ groupOf B := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_residuals.mp hx
  rw [← translate, add_sub_cancel_left]
  exact ⟨a,rfl⟩

namespace Matched

variable {φ : Draw k n}

/-- Multiplicity is measured before dropping either row projection. -/
theorem raw_length_eq_pairCount (ok : Matched B t₁ h xs coord φ raw)
    (ind : LinearIndependent ℚ B.col) (nd : xs.Nodup) :
    raw.length = Truncate.pairCount coord (origin (shifted B t₁ h))
      (residuals B (shifted B t₁ h) xs) φ := by
  rw [← sum_fiber_lengths ok.nodup, Truncate.pairCount]
  rw [lookup_count coord φ (translated B (shifted B t₁ h) xs)]
  apply ok.sum_chosen ind
  intro d hd
  have count := group_card B h t₁ ind nd d 0
  rw [chosen_normal hd] at count
  exact (ok.fiber_perm nd hd).length_eq.trans count.symm

/-- A draw may permute tied payloads. Neither projected length changes. -/
theorem rectangleCount_eq_triples (ok : Matched B t₁ h xs coord φ raw)
    (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    {d : Coeff n} (hd : d ∈ chosen raw) (w T : ℕ) :
    rectangleCount (prepare B t t₁ t₂) h w T (selectPairs raw d) =
      triples (groupOf B) (residuals B (shifted B t₁ h) xs) T w (keyTag B t₁ h d) := by
  have count := schedule_length_eq_triples place ind h xs d 0 w T
  dsimp only at count
  rw [chosen_normal hd] at count
  rw [rectangleCount_eq, kept_length_eq _ (ok.mem_fiber hd), kept_length_eq _ (ok.mem_fiber hd)]
  exact count

/-- The selected sum before fixing the draw dimension and block side.
Only the distinct values of the first list matter for the schedule. -/
theorem tasks_eq_triples (ok : Matched B t₁ h xs coord φ raw)
    (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col) (w T : ℕ) :
    tasks (prepare B t t₁ t₂) h w T raw =
      ∑ i ∈ selected (groupOf B) coord (residuals B (shifted B t₁ h) xs) φ,
        triples (groupOf B) (residuals B (shifted B t₁ h) xs) T w i := by
  rw [tasks, ← List.sum_eq_foldr]
  exact ok.sum_chosen ind _ _ fun _ hd => ok.rectangleCount_eq_triples place ind hd w T

section Dense

variable {ψ : Draw (Nat.log 2 #(residuals B (shifted B t₁ h) xs)) n}

/-- The actual second-list length is the third dimension of each call. -/
theorem tasks_eq_blocks (ok : Matched B t₁ h xs coord ψ raw)
    (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col) (ny : ys.Nodup) :
    tasks (prepare B t t₁ t₂) h ys.length (2 ^ block n) raw =
      Meter.blocks coord (residuals B (shifted B t₁ h) xs) (residuals B (shifted B t₂ h) ys) ψ := by
  rw [ok.tasks_eq_triples place ind, Meter.blocks, residuals_card_of_nodup B _ ind ny]

/-- With duplicate second-list inputs one can instead use the actual
length after deduplication by cleared second-list rows. -/
theorem tasks_dedup_eq_blocks (ok : Matched B t₁ h xs coord ψ raw)
    (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col) (ys : List (Coeff n)) :
    let C := prepare B t t₁ t₂
    tasks C h (keepRows (C.V' h) ys).length (2 ^ block n) raw =
      Meter.blocks coord (residuals B (shifted B t₁ h) xs) (residuals B (shifted B t₂ h) ys) ψ := by
  dsimp only
  rw [ok.tasks_eq_triples place ind, Meter.blocks, V_card B h place]

/-- Sum the lengths of the actual schedules on the raw matched fibers. -/
theorem sum_schedule_length (ok : Matched B t₁ h xs coord ψ raw)
    (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col) (ny : ys.Nodup) :
    let C := prepare B t t₁ t₂
    ((chosen raw).map fun d =>
      let ps := selectPairs raw d
      (Split.schedule (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length
        ys.length (2 ^ block n)).length).sum =
      Meter.blocks coord (residuals B (shifted B t₁ h) xs) (residuals B (shifted B t₂ h) ys) ψ :=
  (tasks_eq_sum ..).symm.trans (ok.tasks_eq_blocks place ind ny)

/-- The same schedule identity stated with the reference fibers. -/
theorem sum_reference_schedule_length (ok : Matched B t₁ h xs coord ψ raw)
    (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col) (ny : ys.Nodup) :
    let C := prepare B t t₁ t₂
    ((chosen raw).map fun d =>
      let ps := pairs xs d
      (Split.schedule (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length
        ys.length (2 ^ block n)).length).sum =
      Meter.blocks coord (residuals B (shifted B t₁ h) xs) (residuals B (shifted B t₂ h) ys) ψ := by
  refine Eq.trans ?_ (ok.sum_schedule_length place ind ny)
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  dsimp only
  rw [kept_length_eq _ (ok.mem_fiber hd), kept_length_eq _ (ok.mem_fiber hd)]

/-- Substitute the four measured list lengths in the actual cutoff. -/
theorem gate_eq_meter (ok : Matched B t₁ h xs coord ψ raw)
    (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Schedule) :
    let U := residuals B (shifted B t₁ h) xs
    let V := residuals B (shifted B t₂ h) ys
    gate c (prepare B t t₁ t₂) h xs.length ys.length raw =
      Meter.accept c n #U #V (Truncate.pairCount coord (origin (shifted B t₁ h)) U ψ)
        (Meter.blocks coord U V ψ) := by
  dsimp only
  rw [gate_eq, ok.tasks_eq_blocks place ind ny, ok.raw_length_eq_pairCount ind nx,
    ← residuals_card_of_nodup B (shifted B t₁ h) ind nx,
    ← residuals_card_of_nodup B (shifted B t₂ h) ind ny]

end Dense
end Matched

#print axioms rectangleCount
#print axioms rectangleCount_eq
#print axioms blocks_zero
#print axioms rectangleCount_empty
#print axioms rectangleCount_zero_width
#print axioms tasks
#print axioms tasks_eq_sum
#print axioms tasks_congr
#print axioms gate
#print axioms gate_eq
#print axioms schedule_length_eq_triples
#print axioms translated
#print axioms Matched.raw_length_eq_pairCount
#print axioms Matched.rectangleCount_eq_triples
#print axioms Matched.tasks_eq_triples
#print axioms Matched.tasks_eq_blocks
#print axioms Matched.tasks_dedup_eq_blocks
#print axioms Matched.sum_schedule_length
#print axioms Matched.sum_reference_schedule_length
#print axioms Matched.gate_eq_meter

end CVPRelease.TileRows
