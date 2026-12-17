import ExactCVP.ReleaseEmitCastFrames
import ExactCVP.ReleaseEmitCastPlaced

/-!
# Replacing one conditional step in the joint history

The complete deeper history is kept on the same outcome. Its head
is decoded at the residual rank of the current frame and is shared
by all repetitions of the new forest.
-/

namespace CVPRelease.EmitCast

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame Context)
open SpineLaw (Rows Table reindex depth confidence erase goalSq child_rank)
open GDD.Prob (iidList)
open RecPlan (fair)

variable {p n : ℕ} {A : Spec.Basis p n} {f g : Frame n}

/-- Read the conditional child only once. Width-correctness of the
observation is unnecessary because the recorded call uses the same
total decoder. -/
theorem decoded (ctx : Context (gsLengthSq A) n g) (t : Fin p → ℚ) (q : ℕ)
    (f : Frame n) (xs : Table) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let r := frameReader A t g (SpineLaw.read g.remaining xs)
    let j := depth n g.result.index
    let w := Regime.pad n
    (iidList (SplitPaths.tree j g.cols w r.read) (Cover.repetitions g.cols w q)).map
        (fun trees => finish B y (goalSq f) n trees.flatten) =
      SpineLaw.recorded fair A t q f g xs := by
  dsimp only
  rw [frameReader_eq ctx]
  refine (recorded ctx t q f (SpineLaw.read g.remaining xs)).trans ?_
  rw [SpineLaw.recorded_typed fair ctx,
    SpineLaw.recorded_eq fair ctx, SpineLaw.read_reindex (child_rank ctx)]
  rfl

theorem joint_forest {pre post : List (Frame n)}
    (tr : Spine.Trace (gsLengthSq A) n (pre ++ f :: g :: post)) (t : Fin p → ℚ) (q : ℕ) :
    let μ := SpineLaw.joint fair A t q (pre ++ f :: g :: post).reverse
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let j := depth n g.result.index
    let w := Regime.pad n
    let R := Cover.repetitions g.cols w q
    μ.map (List.drop pre.length) =
      (μ.map (List.drop (pre.length+1))).bind fun h =>
        let child := SpineLaw.read g.remaining (SpineLaw.top h)
        let r := frameReader A t g child
        (iidList (SplitPaths.tree j g.cols w r.read) R).map
          (fun trees => erase (finish B y (goalSq f) n trees.flatten) :: h) := by
  intro μ B y j w R
  have ctx := tr.context g (by simp)
  have tail : μ.map (List.drop (pre.length+1)) =
      SpineLaw.joint fair A t q (g :: post).reverse := by
    have eq := SpineLaw.joint_drop A t q (pre ++ [f]) g post
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at eq
    exact eq
  rw [tail]
  unfold μ
  rw [SpineLaw.joint_drop, SpineLaw.joint_bind]
  apply congrArg (PMF.bind _)
  funext h
  rw [SpineLaw.kernel, PMF.monad_map_eq_map, PMF.map_comp, ← decoded ctx]
  exact PMF.map_comp ..

/-- The conditional transition at the public registers, with the index
taken from the frame and the previous squared scale used for selection. -/
theorem recorded_live {addr : ℕ} {m : LinftySVP.Algorithm.Memory}
    (ctx : Context (gsLengthSq A) n g)
    (h : ForestArgs.Live (ForestArgs.emitArgs n g.cols g.result.index addr) m)
    (t : Fin p → ℚ) (f : Frame n) (child : Rows g.remaining) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let r := frameReader A t g child
    let tree := SplitPaths.tree (m 102).toNat (m 143).toNat (m 25).toNat r.read
    (iidList tree (m 119).toNat).map (fun trees => finish B y (goalSq f) n trees.flatten) =
      SpineLaw.recorded fair A t (confidence n) f g (erase child) ∧
    ForestArgs.tapeSize m r.count = Front.totalBits 0 g.cols (15*0+g.cols)
      (m 102).toNat (m 25).toNat r.count (m 119).toNat := by
  dsimp only
  rw [frameReader_eq ctx, SpineLaw.recorded_typed fair ctx]
  rw [← SpineLaw.step_eq ctx] at h
  let xs := reindex (child_rank ctx) child
  have eq := header_emit (Projector.image A g.start) (projectOff A g.start t) g.variance
    (goalSq f) xs h
  rw [live_eq (l := n-g.start) (Projector.image A g.start) (projectOff A g.start t)
    g.variance xs h] at eq
  exact ⟨eq.2.2.2.2, eq.2.2.1⟩

#print axioms decoded
#print axioms joint_forest
#print axioms recorded_live

end CVPRelease.EmitCast
