import ExactCVP.ReleaseOrientProgram

/-!
# From correct lists to a successful dense order

The real quantities, the split of the minimizer and the favorable
perimeter inequality all occur here, exclusively in proofs. The same
short cover applies to the two orders of the input lists.
-/

namespace CVPRelease.Orient

open Spec ActualTags CVP CVP.ListCard CVP.FixedMoves CVP.Parameters CVP.ParityMass
open CVP.SameCode CVP.Sumset CVP.MoveGeometry Finset
open scoped Classical ENNReal

variable {p n : ℕ} {c : Schedule} {B : Basis p n} {t : Fin p → ℚ}
    {xs ys : List (Coeff n)} {coldSq margin : ℚ}

/-- Equality with the number of distinct residuals rules out repeated
coefficients even without an injectivity assumption on the matrix. -/
theorem good_nodup {d a : ℕ} (good : Lists.Good B t margin d a xs) : xs.Nodup := by
  apply List.Nodup.of_map (residual B t)
  rw [List.nodup_iff_length_dedup_eq, ← List.card_toFinset, List.length_map]
  exact good.2.1

/-- Use the integer rounding bound at the hot rank. The size, translate,
parity and cell facts refer to the very same residual finset. -/
theorem good_table (large : Large c n)
    (good : Lists.Good B t margin (hot c n) (table n) xs) :
    let U := residuals B t xs
    xs.Nodup ∧ #U = xs.length ∧ #U ≤ 2 ^ limit n ∧
      ParityTable (groupOf B) (origin t) U ∧ ∀ u ∈ U, Cell (groupOf B) 3 u := by
  have nd := good_nodup good
  obtain ⟨len, card, _, parity, _, cell, _⟩ := good
  exact ⟨nd, card, card.le.trans (len.trans (Nat.pow_le_pow_right (by decide) large.length_cap)),
    parity, cell⟩

/-- Convert the rational tolerance into the squared-length allowance of
the cold cover, including the factor three from the endpoints. -/
theorem cold_cover (large : Large c n) (hc : 0 < coldSq)
    (adm : Grid.Admissible (groupOf B) (cold c n) (Real.sqrt (coldSq : ℝ))) :
    let a := 3 * (tolerance c n coldSq : ℝ)
    0 ≤ a ∧ ∃ S, ShortCover (groupOf B) a (2 ^ hot c n) S := by
  dsimp only
  rw [tolerance_real c n hc.le, ← mul_assoc]
  exact ⟨by positivity, Recombination.v03_cover (groupOf B) large.toIntegerBounds adm.1 adm.2.2⟩

variable {ρ δ tHot : ℝ} {m : groupOf B} {w : Fin n → Bool}
    {Z : LinftySVP.Algorithm.Program} {T : ℕ → ℕ}

/-- The better of the two actual marginal success probabilities is at
least 7/24. The endpoint witnesses in the two orders may be different. -/
theorem dense_alternative (sched : Fits c ρ δ) (large : Large c n)
    (ind : LinearIndependent ℚ B.col) (hc : 0 < coldSq)
    (adm : Grid.Admissible (groupOf B) (cold c n) (Real.sqrt (coldSq : ℝ)))
    (hm : ‖origin t + (m : Ambient p)‖ ^ 2 = offset (groupOf B) (origin t))
    (usable : Usable B t m (tolerance c n coldSq) tHot w)
    (gx : Lists.Good B (queries B t w).1 (tolerance c n coldSq) (hot c n) (table n) xs)
    (gy : Lists.Good B (queries B t w).2 (tolerance c n coldSq) (hot c n) (table n) ys)
    (calls : Signed.Calls Z T)
    (dense : 2 ^ n < xs.length * ys.length * 2 ^ hot c n) :
    let hit := {o | ∃ z, o = some z ∧ Nearest B t z}
    (7 : ℝ≥0∞) / 24 ≤ max
      ((DenseCoeff.law c B t t 0 (bitLift w) xs ys Z T).toOuterMeasure hit)
      ((DenseCoeff.law c B t 0 t (bitLift w) ys xs Z T).toOuterMeasure hit) := by
  intro hit
  have ends := usable.endpoints gx gy
  simp only [queries_eq] at gx gy ends
  obtain ⟨⟨u, hu, v, hv, uv⟩, ⟨v', hv', u', hu', vu⟩, e, e'⟩ := ends
  obtain ⟨nx, cardx, lenx, px, cx⟩ := good_table large gx
  obtain ⟨ny, cardy, leny, py, cy⟩ := good_table large gy
  obtain ⟨ha, S, short⟩ := cold_cover large hc adm
  have side := Recombination.exists_orientation _ (DenseCoeff.input_range B) e
    px.translated py.translated short ha
  simp only [Nat.cast_pow, Nat.cast_ofNat] at side
  rcases side with left | right
  · apply le_max_of_le_left
    refine DenseCoeff.dense_of_endpoints sched (Twice.Placement.left t) ind nx ny
      e px py hu cx short ha lenx leny ?_ left calls hv ?_
    · rw [cardx, cardy]
      exact dense
    · rw [uv]
      exact hm.le
  · apply le_max_of_le_right
    refine DenseCoeff.dense_of_endpoints sched (Twice.Placement.right t) ind ny nx
      e' py px hv' cy short ha leny lenx ?_ right calls hu' ?_
    · rw [cardy, cardx, Nat.mul_comm ys.length xs.length]
      exact dense
    · rw [vu]
      exact hm.le

#print axioms good_nodup
#print axioms good_table
#print axioms cold_cover
#print axioms dense_alternative

end CVPRelease.Orient
