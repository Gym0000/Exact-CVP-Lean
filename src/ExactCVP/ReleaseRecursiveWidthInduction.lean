import ExactCVP.ReleaseRecursiveWidthPath

/-!
# Simultaneous bounds in both directions of recursion

Going down, the used depth plus the post-cut rank is at most the
original rank. Going up, the actual number of requests counts additive
increments of the row width. The whole-tape bound uses a geometric sum:
for each strict drop in rank the forest budget at least halves.
-/

namespace CVPRelease.RecursiveWidth

open CVP.IntegerAveraging RationalChart LevelBits RecPlan

variable {p m n b W r a f : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p m} {t : Fin p → ℚ} {v : ℚ}
    {ys : List (Vec (m-(Projector.step A v n).cut.val))} {ts : List Tape}

theorem double_rowCap (hr : r < m) : 2 * rowCap n b r ≤ rowCap n b m := by
  refine le_trans ?_ (rowCap_mono (show r+1 ≤ m from hr))
  rw [rowCap_eq, rowCap_eq, ← Nat.mul_assoc, Nat.mul_comm 2, ← pow_succ,
    show r+5*Regime.pad n+4+1 = r+1+5*Regime.pad n+4 by omega]
  exact Nat.mul_le_mul_left _ (by omega)

theorem double_forestBits (hr : r < m) :
    2 * forestBits p n W b r ≤ forestBits p n W b m := by
  unfold forestBits
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (double_rowCap hr)

/-- A certificate for all the strings and the list returned along one
path. The index `r` here is the dimension of that returned list's rows. -/
structure PathBounds (p n W b : ℕ) {r : ℕ} (xs : List (Vec r)) (ts : List Tape) : Prop where
  calls : ts.length ≤ r
  each : ∀ x ∈ ts, x.1 ≤ forestBits p n W b r
  total : bitCount ts ≤ 2 * forestBits p n W b r
  table : TableBounds n b (ts.length * increment p n W) xs

theorem PathBounds.rank {xs : List (Vec r)} (h : PathBounds p n W b xs ts) :
    TableBounds n b (r * increment p n W) xs :=
  h.table.mono (Nat.mul_le_mul_right _ h.calls)

/-- The induction invariant includes the old projection budget and the
variance at depth `a`. A zero first cut is allowed. The successor cut,
when one is needed, is strictly positive. -/
theorem path_bounds (ok : Regime.Valid c n) (path : Path n b f A t v ys ts)
    (h : ChainInput n W A t) (red : Projector.Reduced A) (hv : 0 < v)
    (fit : Spine.Fits (varianceAt p n W a) v)
    (cap : a + (m-(Projector.step A v n).cut.val) ≤ n) :
    PathBounds p n W b ys ts := by
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  induction path generalizing a with
  | exhausted =>
    exact ⟨Nat.zero_le _, by simp, Nat.zero_le _, Nat.zero_le _, List.nodup_nil, by simp⟩
  | terminal =>
    refine ⟨Nat.zero_le _, by simp, Nat.zero_le _, rowCap_pos .., by simp, ?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact fun _ => Nat.pow_pos (by decide : 0 < 2)
  | @more m f A t v u move ts child tail x ih =>
    let z := Projector.step A v n
    let B := Projector.image A z.cut.val
    let y := projectOff A z.cut.val t
    let r := m-z.cut.val
    let l := r-(Projector.step B u n).cut.val
    have ready : Projector.Ready A n := ⟨h.independent, red, h.cols⟩
    have step := ready.step t hn hv
    obtain ⟨proper, next⟩ := step.successor move
    have drop : l < r := Nat.sub_lt (Nat.sub_pos_of_lt proper) next.removes
    have cap' : a+1+l ≤ n := by
      change a + r ≤ n at cap
      omega
    have hB : ChainInput n W B y := project h step.projection.le_cols
    have hu := next.choice.positive
    have huFit := successor_fit ok h red hv fit move
    have below := ih hB step.ready.reduced hu huFit cap'
    have result := forest_bounds ok hB step.ready.reduced hu huFit
      ((Nat.le_add_right ..).trans cap') (Pick.qSq v n z.index) child
      below.table.length below.table.fits
    have small : bitCount ts ≤ forestBits p n W b r :=
      below.total.trans (double_forestBits drop)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]
      exact Nat.succ_le_of_lt (below.calls.trans_lt drop)
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact (below.each e he).trans (forestBits_mono drop.le)
      · obtain rfl := List.mem_singleton.mp he
        exact result.1
    · rw [bitCount_append, two_mul]
      exact Nat.add_le_add small result.1
    · rw [List.length_append, List.length_singleton]
      exact (result.2 x).2

/-- Initialize both invariants once from the rational input. This works
for every fuel value, including zero, and for rectangular inputs. -/
theorem all_paths (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (red : Projector.Reduced A)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hV : Spine.Fits W v)
    (path : Path n b f A t v ys ts) : PathBounds p n W b ys ts := by
  apply path_bounds ok path (start hm hA ha ht) red hv (initial_fit p n hV)
  rw [Nat.zero_add]
  exact (Nat.sub_le ..).trans hm

/-- The supported result has the sharper post-cut rank bound even for
fuel settings different from the public one. -/
theorem grow_bounds (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (red : Projector.Reduced A)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hV : Spine.Fits W v)
    (hys : ys ∈ (grow fair n b f A t v).support) :
    TableBounds n b ((m-(Projector.step A v n).cut.val) * increment p n W) ys := by
  obtain ⟨_, path⟩ := path_of_support hys
  exact (all_paths ok hm hA red hv ha ht hV path).rank

end CVPRelease.RecursiveWidth
