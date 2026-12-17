import ReleaseSpec
import ExactCVP.ReleaseIntegerReverse
import ExactCVP.ReleaseRationalChart

/-!
# Additive bit growth for reverse sampling

Bound the actual affine center before imposing the truncation window.
No independence or correctness of the older suffix row is required. An
upper bound on input field widths is supplied separately from a bound on
the magnitudes of the resulting coefficients.
-/
namespace CVPRelease.AffineGrowth
open CVP CVP.BinaryFiber CVPBase GDD.Sampling RationalChart

variable {k n m p w : ℕ} {B M : ℚ}

def Covered {n : ℕ} (x : Fin n → ℤ) (R : ℚ) : Prop := ∀ i, |(x i:ℚ)| ≤ R

theorem concatenate {z : Fin k → ℤ} {y : Fin (n-k) → ℤ}
    (hz : Covered z M) (hy : Covered y M) : Covered (ChartBasis.concat n z y) M := by
  intro i
  unfold ChartBasis.concat
  split
  · exact hz _
  · exact hy _

theorem later (C : Spec.Basis m n) (i : Fin n) (x : Fin n → ℤ) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (coef : ∀ j, i < j → |gsCoeff C i j| ≤ B)
    (h : Covered x M) : |SmallRank.later C x i| ≤ n * (M*B) := by
  have pos : 0 ≤ M*B := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _j : Fin n, M*B)
  · refine Finset.sum_le_sum fun j _ => ?_
    split
    · rename_i hij
      rw [abs_mul]
      exact mul_le_mul (h j) (coef j hij) (abs_nonneg _) (by positivity)
    · rwa [abs_zero]
  · simp

theorem one {z : ℤ} {c : ℚ} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (center : |c| ≤ B+n*(M*B)) (err : |(z:ℚ)-c| ≤ B) :
    |(z:ℚ)| ≤ M * ((n+2:ℚ)*B) := by
  have BB : B ≤ M*B := le_mul_of_one_le_left (by positivity) hM
  calc
    _ ≤ |(z:ℚ)-c| + |c| := by simpa only [sub_add_cancel] using abs_add_le ((z:ℚ)-c) c
    _ ≤ B + (B+n*(M*B)) := add_le_add err center
    _ ≤ M * ((n+2:ℚ)*B) := by linarith only [BB]

/-- The remaining number of draws decreases strictly to the right. -/
theorem reverse_bound {z : Fin k → ℤ} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (step : ∀ i : Fin k, ∀ R : ℚ, M ≤ R → Covered (Reverse.before i z) R →
      |(z i:ℚ)| ≤ R*B) :
    Covered z (M*B^k) := by
  have localBound (i : Fin k) : |(z i:ℚ)| ≤ M * B^(k-i.val) := by
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      have pow : M ≤ M * B^(k-(i.val+1)) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)
      rw [show k-i.val = k-(i.val+1)+1 by omega, pow_succ, ← mul_assoc]
      apply step i _ pow
      intro j
      rw [Reverse.before]
      split
      · rename_i hij
        exact (ih j hij).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB (Nat.sub_le_sub_left hij k)) (by positivity))
      · simp only [Int.cast_zero,abs_zero]
        positivity
  intro i
  exact (localBound i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hB (Nat.sub_le ..)) (by positivity))

variable {d r : ℕ} (A : Spec.Basis m (15*d+r)) (T : Maps (15*d) r) (J : ℕ)
    (hk : k ≤ 15*d+r) (t : Fin m → ℚ) (y : Fin (15*d+r-k) → ℤ)

/-- Uniform over all choices of sampler bits, including a full sequence
of rejected candidates and the mode fallback. -/
theorem output (hB : 1 ≤ B) (hM : 1 ≤ M) (hy : Covered y M)
    (ht : ∀ i : Fin k, |gsCoordinate (levelMatrix A T J) (i.castLE hk) t| ≤ B)
    (hc : ∀ i : Fin k, ∀ j, i.castLE hk < j → |gsCoeff (levelMatrix A T J) (i.castLE hk) j| ≤ B)
    (q : Fin k → ℚ) (hq : ∀ i, 0 < q i) (hw : ∀ i, ScalarBounds.ratBits (q i) ≤ w)
    (hp : 1 ≤ p)
    (hr : ∀ i, (scalarRadius (scalarCeilWidth (q i)) (scalarBudgetT (1/2^p)) : ℚ) ≤ B)
    (x : Scalar.Tape (IntegerReverse.tapeBits k w p)) :
    let z := IntegerReverse.program w p q (levelCenter A T J hk t y) x
    Covered z (M * ((((15*d+r:ℕ):ℚ)+2)*B)^k) := by
  intro z
  have hb : 1 ≤ (((15*d+r:ℕ):ℚ)+2)*B := one_le_mul_of_one_le_of_one_le
    (by linarith [(Nat.cast_nonneg (α:=ℚ) (15*d+r))]) hB
  apply reverse_bound hb hM
  intro i R le bounded
  have yR : Covered y R := fun j => (hy j).trans le
  have old := concatenate bounded yR
  have sum := later (levelMatrix A T J) (i.castLE hk) _ hB (hM.trans le) (hc i) old
  have h := (IntegerReverse.program_path hq hw hp (levelCenter A T J hk t y) x i).window
  have edge := ((mem_scalarWindow_iff ..).mp h).2
  let a := levelCenter A T J hk t y i (Reverse.before i z)
  have error : |(z i:ℚ)-a| ≤ B := by
    apply le_trans _ (hr i)
    change |(z i:ℝ) - (a:ℝ)| ≤ _ at edge
    exact_mod_cast edge
  apply one (n:=15*d+r) hB (hM.trans le) _ error
  unfold a
  rw [levelCenter_later]
  exact (abs_sub ..).trans (add_le_add (ht i) sum)

end CVPRelease.AffineGrowth
