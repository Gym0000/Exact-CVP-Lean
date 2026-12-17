import ExactCVP.ReleaseLevelBitsDraw

/-!
# Fixed degrees and a single additive increment

The larger of the two center and output budgets can also cover the
reconstruction in the original basis by adding `J`. The incoming suffix
width is added only after this polynomial has been evaluated.
-/

namespace CVPRelease.LevelBits

open CVP.BinaryFiber RationalChart Spine
open CenterBits (centerGrowth outputGrowth)
open ScalarBounds (ratBits)

variable {p n W V J s d m k Y : ℕ}

/-- Monotonicity permits a uniform budget for a family of smaller inputs. -/
theorem H_mono {p' n' W' V' J' : ℕ} (hp : p ≤ p') (hn : n ≤ n') (hW : W ≤ W')
    (hV : V ≤ V') (hJ : J ≤ J') : H p n W V J ≤ H p' n' W' V' J' := by
  unfold H gsBits ProjectionBits.poly ProjectionBits.inputBits ProjectionBits.detBits
    dotBits entryBits
  dsimp only
  gcongr

/-- A sixth-power majorant, independent of the position of the cut. -/
theorem H_le_sixth (p n W V J : ℕ) :
    H p n W V J ≤ 16 * (p + n + W + V + J + 1) ^ 6 := by
  let a := p + n + W + V + J
  calc
    _ ≤ H a a a a a := H_mono (by omega) (by omega) (by omega) (by omega) (by omega)
    _ ≤ 16 * (a + 1) ^ 6 := by
      unfold H gsBits ProjectionBits.poly ProjectionBits.inputBits ProjectionBits.detBits
        dotBits entryBits
      ring_nf
      omega

/-- A common additive increment for centers, sampled integers, and
reconstructed integer coefficients. -/
def growth (p n W V J s : ℕ) : ℕ := centerGrowth n (H p n W V J) s + J

theorem growth_eq (p n W V J s : ℕ) :
    growth p n W V J s =
      n ^ 2 + 2 * (n + 1) * H p n W V J + n * s + 5 * n + 2 + J := by
  rw [growth, CenterBits.centerGrowth_eq]
  ring

/-- A seventh-power bound even if every column is drawn. -/
theorem growth_le_seventh (p n W V J s : ℕ) :
    growth p n W V J s ≤ 64 * (p + n + W + V + J + s + 1) ^ 7 := by
  let a := p + n + W + V + J + s
  have hn : n ≤ a := by omega
  have hs : s ≤ a := by omega
  have hj : J ≤ a := by omega
  have hH : H p n W V J ≤ 16 * (a + 1) ^ 6 := by
    refine (H_le_sixth ..).trans ?_
    gcongr
    omega
  rw [growth_eq]
  calc
    _ ≤ a ^ 2 + 2 * (a + 1) * (16 * (a + 1) ^ 6) + a * a + 5 * a + 2 + a := by gcongr
    _ ≤ 64 * (a + 1) ^ 7 := by ring_nf; omega

/-- The single increment also covers the full denominator product. -/
theorem growth_covers (p n W V J s : ℕ) :
    let h := H p n W V J
    let g := growth p n W V J s
    outputGrowth n h s ≤ g ∧ centerGrowth n h s ≤ g ∧
      liftGrowth n h J s ≤ g ∧ (n + 1) * h ≤ g := by
  intro h g
  change _ ≤ centerGrowth n h s + J ∧ _ ≤ centerGrowth n h s + J ∧
    _ ≤ centerGrowth n h s + J ∧ _ ≤ centerGrowth n h s + J
  unfold liftGrowth CenterBits.centerGrowth CenterBits.dotGrowth
  omega

/-- Specialize a pointwise certificate to one explicit polynomial in
the original parameters. All three bounds have coefficient one on `Y`. -/
theorem DrawBounds.polynomial {M : Maps (15*d) m} {q : Fin k → ℚ}
    {c : Fin k → Reverse.State k → ℚ} {y : Fin (15*d+m-k) → ℤ} {z : Reverse.State k}
    (hb : DrawBounds M J q c y z (H p (15*d+m) W V J) Y s) :
    let U := Y + growth p (15*d+m) W V J s
    (∀ i, (z i).natAbs.size ≤ U) ∧
      (∀ i, ratBits (c i (Reverse.before i z)) ≤ U) ∧
      ∀ j, (Shear.applyT M J (ChartBasis.concat (15*d+m) z y) j).natAbs.size ≤ U := by
  obtain ⟨ho, hc, hl, _⟩ := growth_covers p (15*d+m) W V J s
  exact ⟨fun i => (hb.output i).trans (Nat.add_le_add_left ho Y),
    fun i => (hb.center i).trans (Nat.add_le_add_left hc Y),
    fun j => (hb.lifted j).trans (Nat.add_le_add_left hl Y)⟩

/-- The tape does not pay for the magnitudes of the suffix or the
centers. This expression uses the full rank as an upper bound on `k`. -/
def tapeBudget (p n W V J s : ℕ) : ℕ :=
  n * (774840978 * Nat.pow (s + 3) 2 * (H p n W V J + 4 * s + 42))

theorem tape_le {B : Spec.Basis p (15*d+m)} {Q : ℚ} (hB : LinearIndependent ℚ B.col)
    (hb : ∀ r j, Fits W (B r j)) (hV : Fits V Q) (J : ℕ) (hk : k ≤ 15*d+m) (s : ℕ) :
    Reverse.tapeBits k (RationalReader.width B hk J Q) s ≤ tapeBudget p (15*d+m) W V J s := by
  rw [Reverse.tapeBits_eq]
  have hw := width_le hB hb hV J hk
  exact Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right hw _) _))

end CVPRelease.LevelBits
