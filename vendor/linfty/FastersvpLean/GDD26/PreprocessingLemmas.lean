module

public import FastersvpLean.GDD26.Problem
public import FastersvpLean.GDD26.Hermite

@[expose] public section


/-!
# Elementary preprocessing bounds from GDD26, Appendix A.4

## Modelling notes

The functions `H` and `LittleO`, rational matrices, exact rational squared norms,
and real Euclidean Gram–Schmidt vectors are those of `Preprocessing` and `Problem`.
Real powers are used for the asymptotic exponents. The gcd of integer coordinates
is Mathlib's normalized, nonnegative integer gcd; division is integer division.
The LLL chain is stated for squared lengths as an arbitrary real sequence.
Paper quotations retain the statement's mathematical notation; the PDF text dump
flattens superscripts. The Hermite bound is explicitly left as the requested
external Minkowski result.
-/

noncomputable section

namespace FasterSVP.GDD26

namespace LittleO

end LittleO

/-- **Proposition 3.2, proof in Appendix A.4:** "After size reduction every current basis column in the original space has length at most".
The paper then gives the uniform bound `√(1 + n/4) max{H(n,k), 2^(n/2)} λn(Γ)`.
This squared-length inequality proves the size-reduction step used in that bound. -/
theorem sizeReduced_length_bound {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (hA : SizeReduced A) (j : Fin d) :
    ‖toE (col A j)‖ ^ 2 ≤ ‖gs A j‖ ^ 2 +
      (1 / 4 : ℝ) * ∑ i ∈ Finset.univ.filter (· < j), ‖gs A i‖ ^ 2 := by
  classical
  let s := Finset.univ.filter (fun i : Fin d => i < j)
  let c : Fin d → ℝ := fun i => inner ℝ (gs A i) (toE (col A j)) / ‖gs A i‖ ^ 2
  have hs : Finset.Iio j = s := by ext i; simp [s]
  have ho : ∀ i k : Fin d, i ≠ k → inner ℝ (gs A i) (gs A k) = 0 := by
    intro i k hik
    exact InnerProductSpace.gramSchmidt_orthogonal ℝ (fun i => toE (col A i)) hik
  have hrepr : toE (col A j) = gs A j + ∑ i ∈ s, c i • gs A i := by
    simpa [gs, c, hs] using
      InnerProductSpace.gramSchmidt_def'' ℝ (fun i => toE (col A i)) j
  have horth : inner ℝ (gs A j) (∑ i ∈ s, c i • gs A i) = 0 := by
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [real_inner_smul_right, ho j i (ne_of_gt (Finset.mem_filter.mp hi).2), mul_zero]
  have hsum : ‖∑ i ∈ s, c i • gs A i‖ ^ 2 = ∑ i ∈ s, ‖c i • gs A i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · intro k hk hki
      simp only [real_inner_smul_left, real_inner_smul_right, ho k i hki, mul_zero]
    · exact fun hnot => False.elim (hnot hi)
  have hci : ∀ i ∈ s, |c i| ≤ 1 / 2 := by
    intro i hi
    by_cases hz : gs A i = 0
    · simp [c, hz]
    have hp : 0 < ‖gs A i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hred := hA i j (Finset.mem_filter.mp hi).2
    dsimp only [c]
    rw [abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    rw [real_inner_comm]
    nlinarith
  have hterm : ∀ i ∈ s, ‖c i • gs A i‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖gs A i‖ ^ 2 := by
    intro i hi
    rw [_root_.norm_smul, Real.norm_eq_abs, mul_pow]
    have hc := hci i hi
    have hsq : |c i| ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith [abs_nonneg (c i)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc
    ‖toE (col A j)‖ ^ 2 = ‖gs A j‖ ^ 2 + ‖∑ i ∈ s, c i • gs A i‖ ^ 2 := by
      rw [hrepr]
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    _ = ‖gs A j‖ ^ 2 + ∑ i ∈ s, ‖c i • gs A i‖ ^ 2 := by rw [hsum]
    _ ≤ ‖gs A j‖ ^ 2 + ∑ i ∈ s, (1 / 4 : ℝ) * ‖gs A i‖ ^ 2 :=
      add_le_add_right (Finset.sum_le_sum hterm) _
    _ = _ := by rw [Finset.mul_sum]

end FasterSVP.GDD26
