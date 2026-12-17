import ExactCVP.ReleaseMoves

/-!
# Changing the proof clock does not affect any move in the returned list

The local lemmas below establish cost-independence and polynomial repetition bounds
for the clipped move list and its physical repetition budget.
-/
namespace CVPRelease.WeakStable

/-- `Weak.draw` is invariant under changing the `ExactSVP` certificate or rate parameter `σ`,
because every accepted query to `S` already halts by the earlier observation bound. -/
theorem weak_draw_cost_independent {m n : ℕ} (A : Spec.Basis m n)
    (hA : LinearIndependent ℚ A.col) {S : LinftySVP.Algorithm.Program} {ρ σ : ℝ}
    (hS : Spec.ExactSVP S ρ) (hS' : Spec.ExactSVP S σ) (H : ℕ) :
    Weak.draw A S (Rect.cost hS) H = Weak.draw A S (Rect.cost hS') H := by
  unfold Weak.draw
  suffices hker : Rect.kernel A S (Rect.cost hS) = Rect.kernel A S (Rect.cost hS') by
    rw [hker]
  funext q inst w
  cases h : Rect.prepare A w with
  | none =>
    rw [Rect.kernel_rejected A S _ h, Rect.kernel_rejected A S _ h]
  | some call =>
    rcases call with ⟨D, Q⟩
    obtain ⟨hn, _, _, hQ, _⟩ := Rect.prepare_legal A hA h
    have hst : Rect.states S (Rect.cost hS) Q = Rect.states S (Rect.cost hS') Q := by
      rcases le_total (Rect.cost hS n (Spec.svpBits Q).length)
          (Rect.cost hS' n (Spec.svpBits Q).length) with hle | hle
      · exact (Rect.states_later Q hS hn hQ (Nat.succ_le_succ hle)).symm
      · exact Rect.states_later Q hS' hn hQ (Nat.succ_le_succ hle)
    rw [Rect.kernel_accepted A S _ h, Rect.kernel_accepted A S _ h, hst]

/-- `Weak.tax H` is strictly cubic in `H` (hence polynomial in `n`, `(svpBits A).length`, and `u`). -/
theorem weak_tax_poly_bound (H : ℕ) :
    Weak.tax H < 37748736 * (H + 17) * (H + 1) ^ 2 := by
  unfold Weak.tax
  have hb : Range.binCount H < 2 * (H + 1) := Range.binCount_lt_twice H
  have hbsq : Range.binCount H ^ 2 < 4 * (H + 1) ^ 2 := by nlinarith
  have hpos : 0 < 9437184 * (H + 17) := by omega
  calc 9437184 * (H + 17) * Range.binCount H ^ 2
      < 9437184 * (H + 17) * (4 * (H + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hbsq hpos
    _ = 37748736 * (H + 17) * (H + 1) ^ 2 := by ring


theorem identical {m n : ℕ} (A : Spec.Basis m n) (hA : LinearIndependent ℚ A.col)
    {S : LinftySVP.Algorithm.Program} {ρ σ : ℝ}
    (hS : Spec.ExactSVP S ρ) (hS' : Spec.ExactSVP S σ) (u d k : ℕ) :
    Moves.sample A hS u d k = Moves.sample A hS' u d k := by
  rw [Moves.sample_eq, Moves.sample_eq, weak_draw_cost_independent A hA hS hS']

theorem count (H d k : ℕ) :
    Moves.repetitions H d k ≤ 75497472 * (H+17) * (H+1)^2 * (H+k+2) * 2^(132*d) := by
  rw [Moves.repetitions_eq]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (weak_tax_poly_bound H).le)).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

end CVPRelease.WeakStable
