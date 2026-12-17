import ExactCVP.ReleaseMixedRadixArithmetic

/-!
# A common polynomial budget from the original length

The explicit envelope is cubic in the bit length and cubic in the rank.
Every bound below can instead use the smaller separate field widths.
The rate of the scan includes any fixed polynomial in these widths.
-/

namespace CVPRelease.MixedRadix

open CVP.Parameters
open ScalarBounds (bits)
open Tiny (leafCount)

variable {m n W J L : ℕ} {c : Schedule} {ρ δ : ℝ}

/-- Space for the magnitude and one sign bit of any of the individual
operands. A sum provides a convenient single upper bound. -/
def operandBits (m n W J : ℕ) : ℕ :=
  let H := fieldBits m n W
  let Y := pathBits n H
  codeBits n + (2 * pairBits m n W + 1) + centerBits n H +
    scoreBits m n W Y + pushBits n J Y + 1

def wireWidth (n L : ℕ) := 128 * Nat.pow (n+1) 3 * Nat.pow (L+1) 3

theorem bits_le (n : ℕ) : bits n ≤ n := by
  rw [ScalarBounds.bits_eq_size]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem operand_le (hm : m ≤ L) (hw : W ≤ L) (hj : J ≤ L) (n : ℕ) :
    operandBits m n W J ≤ wireWidth n L := by
  have hcode : codeBits n ≤ 1 + n*(n+2) := by
    unfold codeBits
    gcongr
    omega
  have hbm := (bits_le m).trans hm
  have hbn := bits_le n
  let H := fieldBits L n L
  let Y := pathBits n H
  have hg : ProjectionBits.poly m n W ≤ ProjectionBits.poly L n L := by
    unfold ProjectionBits.poly ProjectionBits.detBits ProjectionBits.inputBits
    dsimp only
    gcongr
  have hp : pairBits m n W ≤ pairBits L n L := by
    unfold pairBits LevelBits.dotBits
    dsimp only
    gcongr
  have hf : fieldBits m n W ≤ H := by
    unfold H fieldBits LevelBits.dotBits
    dsimp only
    gcongr
  have hy : pathBits n (fieldBits m n W) ≤ Y := by
    unfold Y pathBits increment
    gcongr
  have hc : centerBits n (fieldBits m n W) ≤ centerBits n H := by
    unfold centerBits CenterBits.dotGrowth
    gcongr
  calc
    _ ≤ (1+n*(n+2)) + (2*pairBits L n L+1) + centerBits n H +
        (L + 2*(n+(L+scaleBits L n L+Y)+1)) + (n+(L+Y)) + 1 := by
      unfold operandBits scoreBits rowBits pushBits scaleBits
      dsimp only
      gcongr
    _ ≤ _ := by
      unfold Y H wireWidth pairBits fieldBits LevelBits.dotBits ProjectionBits.poly
        ProjectionBits.detBits ProjectionBits.inputBits centerBits CenterBits.dotGrowth
        pathBits increment scaleBits
      simp only [Nat.pow_eq]
      ring_nf
      omega

/-- All signed widths can be read from one cap. The leading 1 in each
inequality also allows a zero magnitude to be stored with its sign. -/
theorem width_components (m n W J : ℕ) :
    let H := fieldBits m n W
    let Y := pathBits n H
    let R := operandBits m n W J
    codeBits n + 1 ≤ R ∧ 2 * pairBits m n W + 1 + 1 ≤ R ∧ H + 1 ≤ R ∧
      Y + 1 ≤ R ∧ centerBits n H + 1 ≤ R ∧ scoreBits m n W Y + 1 ≤ R ∧
      pushBits n J Y + 1 ≤ R := by
  dsimp only [operandBits,centerBits,CenterBits.dotGrowth]
  omega

theorem pair_rate (hc : Fits c ρ δ) {M V : Cost} (hm : ZeroRate c M) (hv : ZeroRate c V) :
    ZeroRate c (fun n l => pairBits (M n l) n (V n l)) := by
  have hg := projection_rate hc hm hv
  have hr := (hm.mul hg).add hg
  exact (hm.add (hr.add hr)).add (ZeroRate.const _ 1)

theorem operand_rate (hc : Fits c ρ δ) {M V K : Cost} (hm : ZeroRate c M)
    (hv : ZeroRate c V) (hk : ZeroRate c K) :
    ZeroRate c (fun n l => operandBits (M n l) n (V n l) (K n l)) := by
  have hf := field_rate hc hm hv
  have hy := path_rate hc hf
  have hraw := ((ZeroRate.const c 2).mul (pair_rate hc hm hv)).add (ZeroRate.const _ 1)
  exact (((((rank_rate hc codeBits).add hraw).add (center_rate hc hf)).add
    (score_rate hc hm hv hy)).add (push_rate hc hk hy)).add (ZeroRate.const _ 1)

theorem width_rate (hc : Fits c ρ δ) : HasRate (restricted c wireWidth) 0 := by
  have he : wireWidth = fun n l => 128*(n+1)^3*(l+1)^3 := by
    funext n l
    simp only [wireWidth,Nat.pow_eq]
  rw [he]
  exact (rank_rate hc (fun n => 128*(n+1)^3)).mul
    (((length_rate c).add (ZeroRate.const _ 1)).power 3)

/-- An explicit loop count for scanning the rectangular input, materializing
the n offset and n² coefficient coordinates by two m-term dots each,
clearing the center and score rows, and pushing a single winning vector.
The Gram–Schmidt table is shared with preprocessing. -/
def setupWork (m n : ℕ) :=
  m*(n+1) + n*(n+1)*(2*m+1) + 2*n*(n+1) + 2*m*(n+1) + n*n

/-- Rank-only radix construction can be charged even if all prefix
products are recomputed separately. -/
def totalWork (n L : ℕ) := n*n + setupWork L n + scanWork units L n

theorem setup_rate (hc : Fits c ρ δ) {M : Cost} (hm : ZeroRate c M) :
    ZeroRate c (fun n l => setupWork (M n l) n) := by
  have hn := rank_rate hc id
  have hnext := rank_rate hc Nat.succ
  have htwo := ZeroRate.const c 2
  have hd := (htwo.mul hm).add (ZeroRate.const _ 1)
  exact ((((hm.mul hnext).add ((hn.mul hnext).mul hd)).add
    ((htwo.mul hn).mul hnext)).add ((htwo.mul hm).mul hnext)).add (hn.mul hn)

theorem total_rate (hc : Fits c ρ δ) : HasRate (restricted c totalWork) 0 :=
  ((rank_rate hc (fun n => n*n)).add (setup_rate hc (length_rate c))).add (scan_rate hc units)

theorem work_le (hm : m ≤ L) (n : ℕ) :
    n*n + setupWork m n + scanWork units m n ≤ totalWork n L := by
  unfold totalWork
  apply Nat.add_le_add _ (scanWork_mono units hm n)
  unfold setupWork
  gcongr

/-- A fixed polynomial per visit still has zero rate. No numerical cutoff
and no bound on the exceptional rank constant is an executable argument. -/
theorem polynomial_rate (hc : Fits c ρ δ) (d : ℕ) :
    HasRate (restricted c (fun n l => totalWork n l * wireWidth n l ^ d)) 0 :=
  ZeroRate.mul (c := c) (f := totalWork) (total_rate hc)
    (ZeroRate.power (f := wireWidth) (width_rate hc) d)

#print axioms operandBits
#print axioms wireWidth
#print axioms setupWork
#print axioms totalWork
#print axioms bits_le
#print axioms pair_rate
#print axioms setup_rate
#print axioms work_le
#print axioms operand_le
#print axioms width_components
#print axioms operand_rate
#print axioms width_rate
#print axioms total_rate
#print axioms polynomial_rate

end CVPRelease.MixedRadix
