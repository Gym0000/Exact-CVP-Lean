import ExactCVP.ReleaseTilePriceRate

/-!
# Pricing the selected rectangles

Only three kinds of directed pairs occur, with a common rectangle label for
the two parts derived from the first table. Repeated entries at rounded
block addresses have the same membership certificates as the other entries.
-/

namespace CVPRelease.TilePrice

open CVP CVP.Recombination CVP.Sumset Finset Truncate
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {L : AddSubgroup E} {U V : Finset E} {u v : E} {edge : E → E → ℤ}
  {n k N w K : ℕ} {T : ℕ → ℕ} {δ θ : ℝ}

/-- Widths are required only on the ordered pairs used by the cyclic tables. -/
def EligibleWidth (L : AddSubgroup E) (U V : Finset E) (edge : E → E → ℤ) (w : ℕ) : Prop :=
  ∀ i ∈ labels L U,
    (∀ x ∈ W L U i, ∀ z ∈ Z L U i, (edge x z).natAbs.size ≤ w) ∧
    (∀ z ∈ Z L U i, ∀ y ∈ V, (edge z y).natAbs.size ≤ w) ∧
    (∀ y ∈ V, ∀ x ∈ W L U i, (edge y x).natAbs.size ≤ w)

variable (hu : ParityTable L u U) (hv : ParityTable L v V) (hV : V.Nonempty)
    (coord : L ≃+ (Fin n → ℤ))

theorem tileTask_width (hw : EligibleWidth L U V edge w)
    {i : E ⧸ L} (hi : i ∈ labels L U) (b : Tile L U V N i) :
    TaskWidth w (tileTask hu hv hV edge hi b) := by
  obtain ⟨ab, bc, ca⟩ := hw i hi
  obtain ⟨hW, hZ⟩ := Recombination.nonempty hi
  exact ⟨fun r s => ab _ (entry _ hW b.1 r).property _ (entry _ hZ b.2.1 s).property,
    fun s t => bc _ (entry _ hZ b.2.1 s).property _ (entry _ hV b.2.2 t).property,
    fun t r => ca _ (entry _ hV b.2.2 t).property _ (entry _ hW b.1 r).property⟩

theorem selected_width (hw : EligibleWidth L U V edge w) (φ : Draw k n)
    {j : Task N (Candidate L (u + v))} (hj : j ∈ selectedTasks hu hv hV edge N coord φ) :
    TaskWidth w j := by
  obtain ⟨⟨i, b⟩, _, rfl⟩ := List.mem_map.mp hj
  exact tileTask_width hu hv hV hw (mem_filter.mp i.property).1 b

/-- An integer price independent of the draw, block addresses and answers.
The domination itself needs no rate hypothesis. -/
theorem selected_fees (hw : EligibleWidth L U V edge w) (T : ℕ → ℕ) (N : ℕ)
    (φ : Draw k n) : ∀ j ∈ selectedTasks hu hv hV edge N coord φ,
      j.fee T ≤ blockFee T N (heightBound w N.size) :=
  fun _ hj => task_fee_le_blockFee T (selected_width hu hv hV coord hw φ hj)

/-- One witness applies even across different output dimensions of the hash. -/
theorem selected_blockFee (hw : EligibleWidth L U V edge w)
    (rate : ∀ p : ℕ, 2 ≤ p → (T p : ℝ) ≤ K * (p : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) :
    ∃ b : ℕ, (b : ℝ) ≤ coefficient K w N.size * (N : ℝ) ^ (3 - θ) ∧
      ∀ (k : ℕ) (φ : Draw k n), ∀ j ∈ selectedTasks hu hv hV edge N coord φ, j.fee T ≤ b :=
  ⟨blockFee T N (heightBound w N.size), blockFee_rate rate hθ hle hN w,
    fun _ => selected_fees hu hv hV coord hw T N⟩

open CVP.Parameters

/-- The actual power-of-two block side has binary length `block n + 1`. -/
def denseFee (T : ℕ → ℕ) (w n : ℕ) : ℕ :=
  blockFee T (Nat.pow 2 (block n)) (heightBound w (block n + 1))

/-- Evaluate the polynomial at the binary length of the scheduled side. -/
def denseCoefficient (K w n : ℕ) : ℕ := coefficient K w (block n + 1)

/-- The two block hypotheses in `Truncate.dense_signed`, using the schedule's
own saving. No condition on any individual task fee is assumed. -/
theorem denseFee_spec {c : Schedule} {ρ : ℝ} (sched : Fits c ρ δ)
    (hw : EligibleWidth L U V edge w)
    (rate : ∀ p : ℕ, 2 ≤ p → (T p : ℝ) ≤ K * (p : ℝ) ^ (3 - δ)) :
    (denseFee T w n : ℝ) ≤ denseCoefficient K w n *
      ((2 ^ block n : ℕ) : ℝ) ^ (3 - theta c) ∧
    ∀ (φ : Draw (Nat.log 2 #U) n),
      ∀ j ∈ selectedTasks hu hv hV edge (2 ^ block n) coord φ, j.fee T ≤ denseFee T w n := by
  obtain ⟨pos, lt, _⟩ := sched.theta_bounds
  have bound := blockFee_rate rate pos lt.le (Nat.two_pow_pos (block n)) w
  have fees := selected_fees (k := Nat.log 2 #U) hu hv hV coord hw T (2 ^ block n)
  rw [Nat.size_pow] at bound fees
  exact ⟨bound, fees⟩

/-- Exact existential interface for the block charge, allowing a larger
common constant to cover fixed and pair work as well. -/
theorem dense_blockFee {c : Schedule} {ρ : ℝ} (sched : Fits c ρ δ)
    (hw : EligibleWidth L U V edge w)
    (rate : ∀ p : ℕ, 2 ≤ p → (T p : ℝ) ≤ K * (p : ℝ) ^ (3 - δ))
    {C : ℕ} (hc : denseCoefficient K w n ≤ C) :
    ∃ b : ℕ, (b : ℝ) ≤ C * ((2 ^ block n : ℕ) : ℝ) ^ (3 - theta c) ∧
      ∀ (φ : Draw (Nat.log 2 #U) n),
        ∀ j ∈ selectedTasks hu hv hV edge (2 ^ block n) coord φ, j.fee T ≤ b := by
  obtain ⟨bound, fees⟩ := denseFee_spec hu hv hV coord sched hw rate
  exact ⟨denseFee T w n, bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (by positivity)), fees⟩

#print axioms EligibleWidth
#print axioms tileTask_width
#print axioms selected_width
#print axioms selected_fees
#print axioms selected_blockFee
#print axioms denseFee
#print axioms denseCoefficient
#print axioms denseFee_spec
#print axioms dense_blockFee

end CVPRelease.TilePrice
