import ExactCVP.ReleaseTotalWidthGrid

/-!
# The original-coordinate reader and its forest

At the top level the reader takes a binary shear, while the recursive
constructor uses zero-row shears. The actual suffix table is shared by
all repetitions and all matrices. Its confidence parameter is b here.
The caller in Forest.program increases that parameter by the logarithm
of the original rank budget.
-/

namespace CVPRelease.TotalWidth

open CVP.IntegerAveraging RecPlan
open RecursiveWidth (Path TableBounds Tape bitCount forestBits increment increment_le
  polynomial markBits markBits_mono length_bits depth_le initial_fit prepare_bounds start)

variable {p n d m W b l : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p (15*d+m)} {t : Fin p → ℚ} {v : ℚ}
    {child : List (Vec (15*d+m-(Projector.step A v n).cut.val))}

/-- Even an additional lift after a zero first cut fits the original
degree-eleven majorant. -/
theorem lift_le_polynomial (p W : ℕ) (hl : l ≤ n) :
    (l+1) * increment p n W ≤ polynomial p n W := by
  unfold polynomial
  rw [Nat.pow_eq, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ (p+n+W+1)]
  exact Nat.mul_le_mul (by omega) (increment_le p n W)

/-- Total top-level tape allowance. Each repetition pays once for its
matrix and once per arrival for the mark and the full route. -/
def shearBits (p n W b d m R : ℕ) : ℕ :=
  R * (15*d*m + Nat.pow 2 (15*d+m-d+4*Regime.pad n) *
    (markBits p n W (8*n+b+5) + Regime.pad n))

theorem shearBits_le (p n W b d m R : ℕ) :
    shearBits p n W b d m R ≤
      R * (15*d*m + 2^(15*d+m-d+4*CVP.Parameters.padding n) *
        (10^12 * (p+n+W+b+1)^16)) := by
  rw [shearBits, Nat.pow_eq, ← Regime.pad_eq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (RecursiveWidth.record_bits_le ..)) _)

/-- Use the actual cut and the actual reader depth. The suffix may have
come from any tape. Its width parameter l counts paid increments. -/
theorem shear_of_table (ok : Regime.Valid c n) (hm : 15*d+m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hc : TableBounds n b (l * increment p n W) child) :
    let z := Projector.step A v n
    let J := Forest.depth A v n + 1
    let reader := SeriesRows.prepare A (Nat.le_of_lt_succ z.cut.isLt) t v n z.index J child
    reader.count ≤ markBits p n W (ScalarBounds.bits child.length) ∧
      reader.count ≤ markBits p n W (8*n+b+5) ∧
      ∀ M x, ForestBound.Fits ((l+1) * increment p n W) (reader.read M x) := by
  intro z J reader
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  have hQ := window_fit ok A (initial_fit p n hV) (Nat.zero_le n)
  have hJ : J ≤ n := (level_le A v hn).trans (depth_le ok)
  obtain ⟨bits, draws⟩ := prepare_bounds (start hm hA ha ht) hn hv hQ hJ
    (Nat.le_of_lt_succ z.cut.isLt) child hc.fits
  exact ⟨bits, bits.trans (markBits_mono (length_bits ((Nat.sub_le ..).trans hm) hc.length)),
    draws⟩

/-- For any supported suffix table, all shears and all tapes have the
same polynomial coefficient bound, including the empty-table branch. -/
theorem shear_bounds (ok : Regime.Valid c n) (hm : 15*d+m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hc : child ∈ (build fair n b A t v).support) :
    let z := Projector.step A v n
    let r := 15*d+m-z.cut.val
    let U := (r+1) * increment p n W
    let J := Forest.depth A v n + 1
    let reader := SeriesRows.prepare A (Nat.le_of_lt_succ z.cut.isLt) t v n z.index J child
    U ≤ 72 * (p+n+W+1)^11 ∧
      reader.count ≤ markBits p n W (ScalarBounds.bits child.length) ∧
      reader.count ≤ markBits p n W (8*n+b+5) ∧
      ∀ M x, ∀ j, (reader.read M x j).natAbs.size ≤ U ∧ (reader.read M x j).natAbs < 2^U := by
  intro z r U J reader
  have table := build_rank_bounds ok hm hA hv ha ht hV hc
  obtain ⟨obs, bits, draws⟩ := shear_of_table ok hm hA hv ha ht hV table
  exact ⟨lift_le_polynomial p W ((Nat.sub_le ..).trans hm), obs, bits,
    fun M x j => ⟨(draws M x).size j, draws M x j⟩⟩

/-- Sum the requests of the recursive path and the single additional
forest request. The latter is based on the observed child, and covers
every matrix, every route and the live states of all clipped trees. -/
theorem shear_paths {ts : List Tape} {f : ℕ}
    (ok : Regime.Valid c n) (hm : 15*d+m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (path : Path n b f A t v child ts) (a R : ℕ) :
    let z := Projector.step A v n
    let r := 15*d+m-z.cut.val
    let j := Forest.depth A v n
    let w := Regime.pad n
    let reader := SeriesRows.prepare A (Nat.le_of_lt_succ z.cut.isLt) t v n z.index (j+1) child
    let L := Front.totalBits d m (15*d+m) j w reader.count R
    let U := (ts.length+1) * increment p n W
    U ≤ 72 * (p+n+W+1)^11 ∧
      L ≤ shearBits p n W b d m R ∧
      bitCount ts + L ≤ 2 * forestBits p n W b r + shearBits p n W b d m R ∧
      ∀ x : Front.Bits L,
        let roots := Front.execute Shear.splitCoeffs Shear.splitIndex j a w R reader.read x
        ForestBound.ForestFits U Shear.splitCoeffs Shear.splitIndex a w
            (Front.readHistory j w R reader.read x) ∧
          roots.length ≤ R * 2^(a+19*d+4*w) ∧
          ∀ y ∈ roots, ForestBound.Fits U y := by
  intro z r j w reader L U
  have chain := all_paths ok hm hA hv ha ht hV path
  obtain ⟨_, paid, draws⟩ := shear_of_table ok hm hA hv ha ht hV chain.table
  have cost : L ≤ shearBits p n W b d m R := by
    unfold L
    rw [Front.totalBits_eq]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add paid (routing_le ok A v))) _)
  have steps := chain.calls.trans ((Nat.sub_le ..).trans hm)
  exact ⟨lift_le_polynomial p W steps, cost, Nat.add_le_add chain.total cost,
    fun x => ForestBound.execute_bounds Shear.splitCoeffs Shear.splitIndex
      j a w R reader.read draws x⟩

end CVPRelease.TotalWidth
