import ExactCVP.ReleaseTotalWidthBuild
import ExactCVP.ReleasePrepared

/-!
# Width and rank savings at every position tried by the driver

The decoded square is positive before filtering. The filter separately
certifies the rank saving for each retained position. Both arguments are
independent of which scales satisfy the Gaussian estimates.
-/

namespace CVPRelease.TotalWidth

open CVP.IntegerAveraging RecPlan
open RecursiveWidth (Path PathBounds TableBounds Tape bitCount forestBits forestBits_mono
  increment build_support_iff)

variable {p n d W b f : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}

/-- A uniform input field budget for the entire grid, computed from the
dimensions and any bound on the initial matrix and target fields. -/
def gridWidth (p n W : ℕ) : ℕ :=
  2 * Grid.storedBits n (Grid.matrixHeight p n W)

theorem le_gridWidth (p n W : ℕ) : W ≤ gridWidth p n W := by
  unfold gridWidth Grid.storedBits Grid.matrixHeight Grid.height
  omega

theorem gridWidth_mono {p' n' W' : ℕ} (hp : p ≤ p') (hn : n ≤ n') (hw : W ≤ W') :
    gridWidth p n W ≤ gridWidth p' n' W' := by
  unfold gridWidth Grid.storedBits Grid.steps Grid.matrixHeight Grid.height Grid.denomBits
  gcongr

/-- The extra width for a squared grid position is polynomial even before
reducing the numerator and denominator by their common divisor. -/
theorem gridWidth_le (p n W : ℕ) : gridWidth p n W ≤ 8 * (p+n+W+1)^5 := by
  have diag (l : ℕ) : gridWidth l l l ≤ 8 * (l+1)^5 := by
    unfold gridWidth Grid.storedBits Grid.steps Grid.matrixHeight Grid.height Grid.denomBits
    ring_nf
    omega
  exact (gridWidth_mono (by omega) (by omega) (by omega)).trans (diag (p+n+W))

/-- A zero numerator also fits the grid's convention of charging one
digit, since the corresponding denominator is positive. -/
theorem entryBits_le (ha : ∀ i j, Spine.Fits W (A i j)) : Grid.entryBits A ≤ W := by
  have upper {k : ℕ} (g : Fin k → ℕ) (h : ∀ i, g i ≤ W) : Grid.maxOf g ≤ W := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Grid.maxOf, List.ofFn_succ, List.foldr_cons]
      exact Nat.max_le.mpr ⟨h 0, ih _ (fun i => h i.succ)⟩
  apply upper
  intro i
  apply upper
  intro j
  have hd := (Nat.log2_lt (A i j).den_pos.ne').mpr (ha i j).2
  refine Nat.max_le.mpr ⟨?_, hd⟩
  by_cases hz : (A i j).num.natAbs = 0
  · rw [hz, show Nat.log2 0 = 0 by decide]
    omega
  exact (Nat.log2_lt hz).mpr (ha i j).1

/-- Every decoded square is positive and its reduced rational fields fit
the budget for the two unreduced integers. This includes rank zero. -/
theorem width_spec (mem : q ∈ GridSolve.widths A) :
    0 < q ∧ Spine.Fits (gridWidth p n (Grid.entryBits A)) q := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  have valid := Grid.matrixGrid_valid A hx
  constructor
  · rw [GridSolve.decode_eq, ← Rat.cast_pos (K := ℝ), Grid.square_cast]
    exact sq_pos_of_pos valid.2.2
  · obtain ⟨num, den⟩ := Grid.square_bits (q := Grid.square x)
      (u := Grid.denomBits p n (Grid.entryBits A)) (v := p + Grid.entryBits A)
      (n := n) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hd : 0 < (Grid.square x).2 := Nat.mul_pos valid.2.1 valid.2.1
    apply CenterBits.fits_iff.mpr
    apply ScalarBounds.ratBits_fraction (n := ((Grid.square x).1 : ℤ))
      (d := ((Grid.square x).2 : ℤ)) (Int.natCast_ne_zero.mpr hd.ne')
    · rw [GridSolve.decode_eq, Int.cast_natCast, Int.cast_natCast]
    · rw [Int.natAbs_natCast]
      exact num
    · rw [Int.natAbs_natCast]
      exact den

/-- Grid membership gives positivity, and the filter gives the saving. -/
theorem position_spec (mem : q ∈ GridSolve.positions A d) :
    0 < q ∧ n-(Projector.step A q n).cut.val + 16*d ≤ n :=
  ⟨(width_spec (List.mem_filter.mp mem).1).1, GridSolve.saved A mem⟩

theorem position_fit (ha : ∀ i j, Spine.Fits W (A i j)) (mem : q ∈ GridSolve.positions A d) :
    Spine.Fits (gridWidth p n W) q :=
  (width_spec (List.mem_filter.mp mem).1).2.mono (gridWidth_mono le_rfl le_rfl (entryBits_le ha))

variable {ys : List (Vec (n-(Projector.step A q n).cut.val))} {ts : List Tape}

/-- The sum of the requests on each path satisfies a uniform bound
across all retained positions at parameter d, for any fuel. -/
theorem position_paths (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (mem : q ∈ GridSolve.positions A d) (hQ : Spine.Fits W q)
    (path : Path n b f A t q ys ts) :
    PathBounds p n W b ys ts ∧ bitCount ts ≤ 2 * forestBits p n W b (n-16*d) := by
  obtain ⟨hq, saved⟩ := position_spec mem
  have bound := all_paths ok le_rfl hA hq ha ht hQ path
  exact ⟨bound, bound.total.trans (Nat.mul_le_mul_left _
    (forestBits_mono (Nat.le_sub_of_add_le saved)))⟩

/-- Separate the saved-rank exponential from the explicit polynomial
in the dimensions, original field width and confidence. -/
theorem position_total_le (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (mem : q ∈ GridSolve.positions A d) (hQ : Spine.Fits W q)
    (path : Path n b f A t q ys ts) :
    let s := n-16*d
    let w := CVP.Parameters.padding n
    bitCount ts ≤ 2^(s+5*w+5) * (s+w+b+1) * (10^12 * (p+n+W+b+1)^16) := by
  intro s w
  have rank : n-(Projector.step A q n).cut.val ≤ s :=
    Nat.le_sub_of_add_le (position_spec mem).2
  refine (position_paths ok hA ha ht mem hQ path).1.total_le.trans ?_
  unfold w
  gcongr

/-- The saved rank also bounds every coefficient independently of the
number of calls on the particular producing path. -/
theorem position_build (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (mem : q ∈ GridSolve.positions A d) (hQ : Spine.Fits W q)
    (hys : ys ∈ (build fair n b A t q).support) :
    TableBounds n b ((n-16*d) * increment p n W) ys := by
  obtain ⟨hq, saved⟩ := position_spec mem
  exact (build_rank_bounds ok le_rfl hA hq ha ht hQ hys).mono
    (Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le saved))

/-- No variance or field bound is needed as input to this version. The
same W works at all d and all q visited by the grid loops. -/
theorem positions_from_input (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (t : Fin p → ℚ) (mem : q ∈ GridSolve.positions A d) :
    let W := gridWidth p n (LevelBits.inputWidth A t)
    0 < q ∧ Spine.Fits W q ∧ n-(Projector.step A q n).cut.val + 16*d ≤ n ∧
      ∀ b, ∀ ys ∈ (build fair n b A t q).support,
        TableBounds n b ((n-16*d) * increment p n W) ys ∧
        (∃ ts, Path n b (n+1) A t q ys ts) ∧
        ∀ ts, Path n b (n+1) A t q ys ts →
          PathBounds p n W b ys ts ∧ bitCount ts ≤ 2 * forestBits p n W b (n-16*d) := by
  intro W
  obtain ⟨ha, ht⟩ := (LevelBits.inputWidth_le_iff (A := A) (t := t)).mp le_rfl
  have hQ := position_fit ha mem
  have le : LevelBits.inputWidth A t ≤ W := le_gridWidth ..
  have ha' := fun i j => (ha i j).mono le
  have ht' := fun i => (ht i).mono le
  obtain ⟨hq, saved⟩ := position_spec mem
  exact ⟨hq, hQ, saved, fun _ _ hys =>
    ⟨position_build ok hA ha' ht' mem hQ hys, build_support_iff.mp hys,
      fun _ path => position_paths ok hA ha' ht' mem hQ path⟩⟩

end CVPRelease.TotalWidth
