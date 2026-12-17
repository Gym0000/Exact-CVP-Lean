import ExactCVP.ReleaseMovesPrefix

/-!
# Simultaneous nets for a finite family of grid positions

A coupling is specified by its marginals. In particular a single stream
induces all the required marginals by taking prefixes, even if different
positions use different rank budgets. The cutoff exponent is common to
the entire rational matrix grid.
-/

namespace CVPRelease.Moves

open CVP CVP.ListCard CVP.GaussianMass
open GDD.Prob

variable {m n u : ℕ} (A : Spec.Basis m n)

/-- Public cutoff exponent, determined before choosing any grid positions. -/
def gridExponent : ℕ :=
  n + 2 + Grid.storedBits n (Grid.matrixHeight m n (Grid.entryBits A))

/-- The numerator bound for the original widths suffices for every encoded
square. A positive integer denominator can only decrease the width. -/
theorem grid_room {w : Grid.Width} (hw : w ∈ Grid.squares (Grid.matrixGrid A)) :
    4*n*Real.sqrt (((w.1:ℚ) / w.2 : ℚ):ℝ) ≤ (2:ℝ)^gridExponent A := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  let L := Grid.storedBits n (Grid.matrixHeight m n (Grid.entryBits A))
  have den : (1:ℝ) ≤ p.2 := by
    exact_mod_cast (show 1 ≤ p.2 from (Grid.matrixGrid_valid A hp).2.1)
  have top : (p.1:ℝ) ≤ 2^L := by
    exact_mod_cast (Nat.size_le.mp (Grid.matrixGrid_bits A hp).1).le
  have width : Grid.value p ≤ 2^L := (div_le_self (Nat.cast_nonneg _) den).trans top
  have rank : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [Grid.sqrt_square, gridExponent, pow_add, pow_add]
  have factor : 4*(n:ℝ) ≤ 2^n * 2^2 := by linarith only [rank]
  exact mul_le_mul factor width (Grid.matrixGrid_valid A hp).2.2.le (by positivity)

variable {S : FasterSVP.RAM.Program} {ρ : ℝ} (hS : Spec.ExactSVP S ρ)
    (hA : LinearIndependent ℚ A.col) {ι Ω : Type*} (I : Finset ι)
    (d : ι → ℕ) (q : ι → ℚ) {ℓ : ℕ}
    (size : I.card ≤ 2^(ℓ+2))
    (hq : ∀ i ∈ I, 0 < q i) (hd : ∀ i ∈ I, 1 ≤ d i)
    (hn : ∀ i ∈ I, 132*d i ≤ n)
    (hg : ∀ i ∈ I, logRatio (groupOf A) (Real.sqrt (q i:ℝ)) ≤ 17*d i)
    (room : ∀ i ∈ I, 4*n*Real.sqrt (q i:ℝ) ≤ (2:ℝ)^u)

include hA size hq hd hn hg room in
/-- Any coupling of the specified coefficient-list marginals works. The
two spare confidence bits already pay for up to four positions at ℓ = 0. -/
theorem coupled_grid (k : ℕ) (μ : PMF Ω) (read : ι → Ω → List (Spec.Coeff n))
    (law : ∀ i ∈ I, μ.map (read i) = sample A hS u (d i) (k+ℓ)) :
    1 - 1 / (2:ℝ)^k ≤ eventProb μ
      {ω | ∀ i ∈ I, NetDepth.Covered A (d i) (q i) (read i ω)} := by
  let bad (i : ι) := (read i) ⁻¹' {xs | NetDepth.Covered A (d i) (q i) xs}ᶜ
  have each (i : ι) (hi : i ∈ I) : eventProb μ (bad i) ≤ 1 / (2:ℝ)^(ℓ+2+k) := by
    have fail := sample_failure A hS hA (hq i hi) (hd i hi) (hn i hi)
      (hg i hi) (room i hi) (k+ℓ)
    rw [← law i hi, eventProb_map, show k + ℓ + 2 = ℓ + 2 + k by omega] at fail
    exact fail
  apply sub_le_comm.mp
  rw [← eventProb_compl]
  refine (eventProb_mono μ ?_).trans (union_le μ I bad size each)
  intro ω fail
  by_contra none
  apply fail
  intro i hi
  by_contra miss
  exact none (Set.mem_iUnion₂.mpr ⟨i, hi, miss⟩)

include hA size hq hd hn hg room in
/-- A concrete common stream for the whole family. Each index takes only
its own prefix. An upper bound on the budgets fixes the stream length. -/
theorem prefix_grid (k D : ℕ) (cap : ∀ i ∈ I, d i ≤ D) :
    let H := Weak.height A u
    1 - 1 / (2:ℝ)^k ≤ eventProb (stream A hS u (repetitions H D (k+ℓ)))
      {xs | ∀ i ∈ I, NetDepth.Covered A (d i) (q i)
        (takeMoves A u (repetitions H (d i) (k+ℓ)) xs)} := by
  intro H
  exact coupled_grid A hS hA I d q size hq hd hn hg room k _
    (fun i => takeMoves A u (repetitions H (d i) (k+ℓ)))
    (fun i hi => takeMoves_law A hS (repetitions_mono H (k+ℓ) (cap i hi)))

end CVPRelease.Moves
