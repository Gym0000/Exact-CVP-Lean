import ExactCVP.ReleaseEmitCastForest

/-!
# One edge of a projection spine

The current frame supplies the cumulative projection, variance, cut
and index. The previous frame supplies the selection scale. The reader
can use the recorded cut and index directly.
-/

namespace CVPRelease.EmitCast

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame Context Follows)
open SpineLaw (Rows reindex depth confidence erase goalSq child_rank backFrame)
open GDD.Prob (iidList)
open RecPlan (fair)

variable {p n : ℕ} {A : Spec.Basis p n} {f g : Frame n}

/-- Direct offset from a stored child to the physical coefficient rank. -/
theorem frameRank (g : Frame n) : 15*0+g.cols-g.cut = g.remaining := by
  have offset (k : ℕ) : n-g.start-k = n-(g.start+k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.sub_succ, ih, Nat.add_succ, Nat.sub_succ]
  exact (congrArg (· - g.cut) (rank g.cols)).trans (offset g.cut)

def frameReader (A : Spec.Basis p n) (t : Fin p → ℚ) (g : Frame n)
    (child : Rows g.remaining) : TableReader.Reader 0 g.cols :=
  let B := Projector.image A g.start
  let y := projectOff A g.start t
  let cut : g.cut ≤ 15*0+g.cols := g.cut_le.trans (rank g.cols).ge
  SeriesRows.prepare (widen B) cut y g.variance n g.result.index (depth n g.result.index + 1)
    (reindex (frameRank g) child)

theorem frame_words (g : Frame n) (child : Rows g.remaining) :
    ForestArgs.rowWords (reindex (frameRank g) child) = ForestArgs.rowWords child ∧
    (reindex (frameRank g) child).length = child.length :=
  ⟨SpineLaw.row_words _ _, List.length_map _⟩

/-- Congruence for two windows, including the List.map on their inputs. -/
theorem prepare_eq {l c k k' i i' : ℕ} (B : Spec.Basis p (15*0+l)) (y : Fin p → ℚ)
    (v : ℚ) (n : ℕ) (xs : Rows c) (hk : k ≤ 15*0+l) (hk' : k' ≤ 15*0+l)
    (h : 15*0+l-k = c) (h' : 15*0+l-k' = c) (hc : k = k') (hi : i = i') :
    SeriesRows.prepare B hk y v n i (depth n i + 1) (reindex h xs) =
      SeriesRows.prepare B hk' y v n i' (depth n i' + 1) (reindex h' xs) := by
  subst k' i'
  rfl

theorem frameReader_eq (ctx : Context (gsLengthSq A) n g) (t : Fin p → ℚ)
    (child : Rows g.remaining) :
    frameReader A t g child =
      prepared (Projector.image A g.start) (projectOff A g.start t) g.variance n
        (reindex (child_rank ctx) child) := by
  let B := Projector.image A g.start
  have win := window B g.variance n
  have hz : Projector.step B g.variance n = g.result := SpineLaw.step_eq ctx
  rw [hz] at win
  unfold frameReader prepared childRows
  dsimp only
  erw [SpineLaw.reindex_trans]
  exact prepare_eq _ _ _ _ _ _ _ _ _ win.2.1.symm win.1.symm

/-- The projected tree at this record uses exactly the mark used in
`SpineLaw.recorded`. This includes the zero-width terminal child. -/
theorem frame_one (ctx : Context (gsLengthSq A) n g) (t : Fin p → ℚ)
    (child : Rows g.remaining) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let a := SpineLaw.marks B y g.variance n g.result (erase child)
    let j := depth n g.result.index
    let w := Regime.pad n
    (SplitPaths.tree j g.cols w (frameReader A t g child).read).map lowerRows =
      ProjectForest.one j w a.sample := by
  intro B y a j w
  have ha : a = mark B y g.variance n (reindex (child_rank ctx) child) := by
    unfold a SpineLaw.marks
    erw [← SpineLaw.step_eq ctx, SpineLaw.read_reindex (child_rank ctx), SpineLaw.read_erase]
    rfl
  rw [ha, frameReader_eq ctx]
  exact one B y g.variance n _ j w

/-- The computed window and physical residual cut in the typed
continuation, before using any stored cut or index. -/
theorem recorded (ctx : Context (gsLengthSq A) n g) (t : Fin p → ℚ) (q : ℕ)
    (f : Frame n) (child : Rows g.remaining) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let r := prepared B y g.variance n (reindex (child_rank ctx) child)
    let j := depth n g.result.index
    let w := Regime.pad n
    let R := Cover.repetitions g.cols w q
    (iidList (SplitPaths.tree j g.cols w r.read) R).map
        (fun trees => finish B y (goalSq f) n trees.flatten) =
      SpineLaw.recorded fair A t q f g (erase child) := by
  intro B y r j w R
  have hj : j = depth n (Projector.step B g.variance n).index :=
    congrArg (fun z => depth n z.index) (SpineLaw.step_eq ctx).symm
  rw [hj, SpineLaw.recorded_typed fair ctx]
  exact emit_physical B y g.variance (goalSq f) n _ q

/-- Typed return at the parent's remaining rank. The input is at the
later frame's remaining rank and can have any number of rows. -/
theorem adjacent (ctx : Context (gsLengthSq A) n g) (edge : Follows f g)
    (t : Fin p → ℚ) (q : ℕ) (child : Rows g.remaining) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let r := frameReader A t g child
    let j := depth n g.result.index
    let w := Regime.pad n
    let R := Cover.repetitions g.cols w q
    (iidList (SplitPaths.tree j g.cols w r.read) R).map
        (fun trees => reindex edge.cols.symm (finish B y (goalSq f) n trees.flatten)) =
      (SpineLaw.recorded fair A t q f g (erase child)).map (reindex edge.cols.symm) := by
  dsimp only
  rw [frameReader_eq ctx, ← recorded ctx]
  exact (PMF.map_comp ..).symm

/-- The same PMF in the local coordinates on which the preceding
recursive invocation actually calls its continuation. -/
theorem local_emit (ctx : Context (gsLengthSq A) n g) (edge : Follows f g)
    (t : Fin p → ℚ) (q : ℕ) (child : Rows g.remaining) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let C := Projector.image (Projector.image A f.start) f.cut
    let x := projectOff (Projector.image A f.start) f.cut (projectOff A f.start t)
    let j := depth n g.result.index
    let w := Regime.pad n
    let R := Cover.repetitions g.cols w q
    let e := f.remaining_eq.symm.trans edge.cols.symm
    (iidList (SplitPaths.tree j g.cols w (frameReader A t g child).read) R).map
        (fun trees => reindex e (finish B y (goalSq f) n trees.flatten)) =
      RecPlan.emit fair C x g.variance (goalSq f) n q
        (SpineLaw.read (f.cols-f.cut-(Projector.step C g.variance n).cut.val) (erase child)) := by
  dsimp only
  rw [SpineLaw.local_emit fair ctx edge, PMF.monad_map_eq_map, frameReader_eq ctx, ← recorded ctx]
  exact (PMF.map_comp ..).symm

/-- Any two neighboring physical records at the public confidence. -/
theorem readback {a d i : ℕ} {C : LevelReuse.Cache n} {seed : PickScan.Fraction}
    {mem : LinftySVP.Algorithm.Memory} {v : ℚ}
    (out : SpineRAM.Output a d (gsLengthSq A) v C seed mem)
    (pos : 0 < v) (val : (seed.num : ℚ) / seed.den = v) (hi : i+1 < (mem 218).toNat)
    (t : Fin p → ℚ) :
    let f := backFrame n mem (i+1)
    let g := backFrame n mem i
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let j := depth n g.result.index
    let w := Regime.pad n
    let R := Cover.repetitions g.cols w (6+Regime.logarithm n)
    SpineRAM.backAddress mem (i+1) + 6 = SpineRAM.backAddress mem i ∧
      Follows f g ∧ g.cols = f.remaining ∧
      ∀ child : Rows g.remaining,
        (iidList (SplitPaths.tree j g.cols w (frameReader A t g child).read) R).map
            (fun trees => finish B y (Pick.qSq f.variance n f.result.index) n trees.flatten) =
          SpineLaw.recorded fair A t (confidence n) f g (erase child) := by
  intro f g B y j w R
  obtain ⟨offset, _, _, _, ctx, edge⟩ := SpineLaw.adjacent out pos val hi
  refine ⟨offset, edge, edge.cols, fun child => ?_⟩
  rw [frameReader_eq ctx]
  exact recorded ctx t (confidence n) f child

#print axioms frameRank
#print axioms frameReader
#print axioms frame_words
#print axioms frameReader_eq
#print axioms frame_one
#print axioms recorded
#print axioms adjacent
#print axioms local_emit
#print axioms readback

end CVPRelease.EmitCast
