import ExactCVP.ReleaseRootDigitsAux

/-!
# Iteration on an arbitrary independent ordered basis

The column cap L is separate from the parameter n used by the search and
the sampler. The first cut may be zero. The first squared length remaining
after a proper cut passes the next lower test, so the residual ranks drop.
No estimate of Gaussian mass or approximation quality enters the induction.
-/

namespace CVPRelease.RootDigits

open CVP CVP.Parameters
open Spec (Basis Coeff)
open RationalChart (projectOff)
open LevelBits (ChainInput)
open RecursiveWidth (Path Tape TableBounds)

variable {m l L n a b f i d r R W V Y : ℕ} {A : Basis m l} {t : Fin m → ℚ} {Q u : ℚ}

/-- Strict progress for positive n, including rectangular calls of rank
larger than n. Only nonnegativity of the squared lengths is needed here. -/
theorem progress (hn : 0 < n) (pos : 0 < Q) (move : (Projector.step A Q n).variance = some u) :
    let k := (Projector.step A Q n).cut.val
    let j := (Projector.step (Projector.image A k) u n).cut.val
    k < l ∧ 0 < u ∧ 0 < j ∧ l-k-j < l-k := by
  obtain ⟨proper, eq⟩ := TotalWidth.variance_eq move
  have sq (j) : 0 ≤ Projector.squares A j := by
    rw [← Rat.cast_nonneg (K := ℝ), Projector.cast_squares, ShortRank.gsSquared, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have next := Spine.next_call_pos hn sq pos proper (Projector.step A Q n).index
  dsimp only
  rw [Projector.step_image, eq]
  exact ⟨proper, next.1, next.2, Nat.sub_lt (Nat.sub_pos_of_lt proper) next.2⟩

/-- Use the projected lengths bounded by the original determinant estimate,
including when the maximum chooses the squared-length branch. -/
theorem successor (h : ChainInput L W A t) (hn : 0 < n)
    (hv : Spine.Fits (variance m L n W V a) Q) (move : (Projector.step A Q n).variance = some u) :
    Spine.Fits (variance m L n W V (a+1)) u := by
  obtain ⟨proper, eq⟩ := TotalWidth.variance_eq move
  let j : Fin l := ⟨(Projector.step A Q n).cut.val, proper⟩
  have hg : Spine.Fits (variance m L n W V a) (Projector.squares A j) := by
    rw [Projector.squares_eq]
    exact (h.projections.lengthSq j).mono ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  rw [eq]
  exact (hv.next hg (TotalWidth.index_bounds A Q hn).2).mono (variance_succ ..)

theorem step_le (hl : l ≤ L) (ha : a ≤ L) :
    budget m l n (ProjectionBits.poly m L W) (variance m L n W V a) ≤ stepBits m L n W V := by
  apply budget_mono le_rfl hl le_rfl le_rfl
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _

/-- The invariant composes on a projected suffix with any shear and any
incoming offset Y. The offset is unchanged and the step counter increases. -/
theorem chain_step {B : Basis m (15*d+r)} {child : Child B Q n} {zs : List (Coeff (15*d+r))}
    (h : ChainInput L W B t) (hn : 0 < n) (pos : 0 < Q)
    (hv : Spine.Fits (variance m L n W V a) Q) (ha : a ≤ L)
    (hy : Rows (Y + i * stepBits m L n W V) child)
    (hz : zs ∈ (Forest.forest B t Q RecPlan.fair n b R child).support) :
    Rows (Y + (i+1) * stepBits m L n W V) zs := by
  obtain ⟨mat, tgt⟩ := h.projections.inputs
  have out := (forest h.independent mat tgt pos hv hn hy hz).2
  rw [Nat.succ_mul i, ← Nat.add_assoc]
  exact out.mono (Nat.add_le_add_left ((increment_mono le_rfl le_rfl le_rfl le_rfl le_rfl
    (depth_le B Q hn)).trans (step_le h.cols ha)) _)

/-- The same return rule on the exact auxiliary request, including the
raw list that existed before selection. -/
theorem chain_emit (h : ChainInput L W A t) (hn : 0 < n) (pos : 0 < Q)
    (hv : Spine.Fits (variance m L n W V a) Q) (ha : a ≤ L)
    {child : Child A Q n} (hy : Rows (Y + i * stepBits m L n W V) child)
    (target : ℚ) (x : Front.Bits (RecursiveWidth.request n b A t Q child)) :
    let j := RecursiveWidth.depth n (Projector.step A Q n).index
    let w := Regime.pad n
    let sample := (RecursiveWidth.mark n A t Q child).sample
    let raw := TableRows.raw (TableRows.standardOrder l) j w (Cover.repetitions l w b) sample x
    let out := RecursiveWidth.onTape n b A t Q target child x
    let U := Y + (i+1)*stepBits m L n W V
    Rows U raw ∧ out.Sublist raw ∧ TableBounds n b U out := by
  intro j w sample raw out U
  obtain ⟨mat, tgt⟩ := h.projections.inputs
  obtain ⟨roots, sub, table⟩ := emit_tape h.independent mat tgt pos hv hn hy b target x
  have le : Y + i*stepBits m L n W V +
      budget m l n (ProjectionBits.poly m L W) (variance m L n W V a) ≤ U := by
    unfold U
    rw [Nat.succ_mul i, ← Nat.add_assoc]
    exact Nat.add_le_add_left (step_le h.cols ha) _
  exact ⟨roots.mono le, sub, table.mono le⟩

section Paths

variable {ys : Child A Q n} {ts : List Tape}

/-- One increment per actual request, also for arbitrary fuel. On the
way down the reserve for later variance updates decreases with the rank. -/
theorem path_bounds (path : Path n b f A t Q ys ts) (h : ChainInput L W A t)
    (hn : 0 < n) (pos : 0 < Q) (hv : Spine.Fits (variance m L n W V a) Q)
    (cap : a + (l-(Projector.step A Q n).cut.val) ≤ L) :
    ts.length ≤ l-(Projector.step A Q n).cut.val ∧
      TableBounds n b (ts.length * stepBits m L n W V) ys := by
  induction path generalizing a with
  | exhausted =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, List.nodup_nil, by simp⟩
  | terminal =>
    refine ⟨Nat.zero_le _, RecursiveWidth.rowCap_pos .., by simp, ?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact fun _ => Nat.pow_pos (by decide : 0 < 2)
  | @more l f A t Q u move ts child tail x ih =>
    let z := Projector.step A Q n
    let B := Projector.image A z.cut.val
    let y := projectOff A z.cut.val t
    let r := l-z.cut.val
    let s := r-(Projector.step B u n).cut.val
    obtain ⟨_, hu, _, drop⟩ := progress hn pos move
    change s < r at drop
    change a + r ≤ L at cap
    have cap' : a+1+s ≤ L := by omega
    have proj : ChainInput L W B y := RecursiveWidth.project h (Nat.le_of_lt_succ z.cut.isLt)
    have fit := successor h hn hv move
    obtain ⟨count, table⟩ := ih proj hu fit cap'
    have rows : Rows (0 + ts.length * stepBits m L n W V) child := by
      rw [Nat.zero_add]
      exact fun v hv => (table.fits v hv).size
    have out := (chain_emit proj hn hu fit ((Nat.le_add_right ..).trans cap') rows
      (Pick.qSq Q n z.index) x).2.2
    rw [Nat.zero_add] at out
    rw [List.length_append, List.length_singleton]
    exact ⟨Nat.succ_le_of_lt (count.trans_lt drop), out⟩

theorem all_paths (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n)
    (path : Path n b f A t Q ys ts) :
    ts.length ≤ l-(Projector.step A Q n).cut.val ∧
      TableBounds n b (ts.length * stepBits m l n W V) ys := by
  apply path_bounds (a := 0) path (ChainInput.start full ha ht) hn pos
  · exact hv.mono ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · rw [Nat.zero_add]
    exact Nat.sub_le ..

/-- The residual-rank bound applies without a schedule, a reduction
certificate, or a rank-to-precision comparison. -/
theorem build (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n)
    (hy : ys ∈ (RecPlan.build RecPlan.fair n b A t Q).support) :
    TableBounds n b ((l-(Projector.step A Q n).cut.val) * stepBits m l n W V) ys := by
  obtain ⟨_, path⟩ := RecursiveWidth.build_support_iff.mp hy
  obtain ⟨count, table⟩ := all_paths full ha ht pos hv hn path
  exact table.mono (Nat.mul_le_mul_right _ count)

end Paths

#print axioms progress
#print axioms successor
#print axioms step_le
#print axioms chain_step
#print axioms chain_emit
#print axioms path_bounds
#print axioms all_paths
#print axioms build

end CVPRelease.RootDigits
