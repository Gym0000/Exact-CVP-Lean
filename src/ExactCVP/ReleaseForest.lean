import ExactCVP.ReleaseRecursive
import ExactCVP.ReleaseJointLists

/-!
# The complete finite experiment up to the raw original roots

The squared width, basis and target are rational. The projection depth,
cuts, weights and tape lengths are computed. One projected list is drawn
and reused in all trees, including every encountered binary matrix.
-/
namespace CVPRelease.Forest
open CVP CVP.ListCard CVP.IntegerAveraging CVP.ParityMass CVP.Parameters
open GDD.Prob RationalChart RecPlan

variable {p d m n a u b R : ℕ} (A : Spec.Basis p (15*d+m)) (t : Fin p → ℚ) (q margin : ℚ)
    {c : CVP.Parameters.Schedule}

def depth (n : ℕ) := 24 * Regime.logarithm n * (Projector.step A q n).index - 1

def forest {M : Type → Type} [Monad M] (bits : SupplyBits M) (n a R : ℕ)
    (xs : List (Vec (15*d+m-(Projector.step A q n).cut.val))) :=
  let z := Projector.step A q n
  let j := depth A q n
  let w := Regime.pad n
  let r := SeriesRows.prepare A (Nat.le_of_lt_succ z.cut.isLt) t q n z.index (j+1) xs
  let L := Front.totalBits d m (15*d+m) j w r.count R
  Front.execute Shear.splitCoeffs Shear.splitIndex j a w R r.read <$> bits L

def program {M : Type → Type} [Monad M] (bits : SupplyBits M) (n a R b : ℕ) :=
  RecPlan.build bits n (b + Regime.logarithm n) A t q >>= forest A t q bits n a R

noncomputable section

theorem forest_law (n a R : ℕ)
    (xs : List (Vec (15*d+m-(Projector.step A q n).cut.val))) :
    let z := Projector.step A q n
    let j := depth A q n
    let w := padding n
    let r := SeriesRows.prepare A (Nat.le_of_lt_succ z.cut.isLt) t q n z.index (j+1) xs
    let L := Front.totalBits d m (15*d+m) j w r.count R
    forest A t q fair n a R xs =
      (Poisson.uniform (Front.Bits L)).map (Front.matrixRoots (Shear.order d m) j a w R r.read) := by
  have e : (Shear.splitIndex : Front.Order d m (15*d+m)) = (Shear.order d m).toFun :=
    funext Shear.splitIndex_eq
  have f : (Shear.splitCoeffs : Front.Split d m (15*d+m)) =
      fun z i => z ((Shear.order d m).invFun i) := funext (fun z => Shear.splitCoeffs_eq z)
  simp only [forest,PMF.monad_map_eq_map,fair,e,f]
  rw [Regime.pad_eq]
  rfl

theorem length {xs} (h : xs ∈ (program A t q fair n a R b).support) :
    xs.length ≤ R * 2^(a+19*d+4*padding n) := by
  obtain ⟨rows,_,hx⟩ := (PMF.mem_support_bind_iff ..).mp h
  rw [forest_law] at hx
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact Front.matrixRoots_length ..

def Useful (a : ℕ) (xs : List (Vec (15*d+m))) : Prop :=
  ∀ us, NetDepth.Covered A d q us →
    Lists.Good A t margin d a (Lists.finish A t q margin d a us xs)

theorem hit (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n)
    (hq : 0 < q) (hδ : 0 ≤ margin)
    (tol : Real.pi / Real.log 2 * (margin:ℝ) ≤ d*(q:ℝ))
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (reps : 32*(min (15*d+m) (a+18*d)+u) ≤ R) (b : ℕ) :
    eventProb (program A t q fair n a R b) {xs | Useful A t q margin a xs}ᶜ ≤
      1/(2:ℝ)^b + Real.exp (-(u:ℝ)) := by
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  have hA := ready.independent
  have proj := (ready.step t hn hq).projection
  let z := Projector.step A q n
  let j := depth A q n
  let _ : DiscreteTopology (CommonTable.P (columnMap A) z.cut.val) := by
    rw [← show groupOf (Projector.image A z.cut.val) = CommonTable.P (columnMap A) z.cut.val from
      Projector.image_chart_group A _]
    infer_instance
  have low := proj.window.index_pos
  have dep : j+1 = 24*ell n*z.index := RecPlan.order n hn low
  have hj := Auxiliary.depth ok low dep
  obtain ⟨bits,red,_⟩ := ok.level (dep.trans_le proj.window.depth_le) sched
  obtain ⟨base,cut,_⟩ := proj.initial d width.2.1
  have first := RecPlan.confidence ok b A t q ready hq
  let μ := RecPlan.build fair n (b+Regime.logarithm n) A t q
  have failed : eventProb μ {xs | Exact A t q n xs}ᶜ ≤ 1/(2:ℝ)^b := by
    rw [eventProb_compl]
    exact sub_le_comm.mp first
  refine (Lists.charge_bad μ (forest A t q fair n a R) {xs | Exact A t q n xs}ᶜ _
    (Real.exp_pos _).le ?_).trans (add_le_add_left failed _)
  intro xs _ good
  have corr := (CorrectRows.at_cut A proj.le_cols t hA xs z.index n _).mpr (not_not.mp good)
  have sample := SeriesRows.precise A proj.le_cols t hA xs (by omega) ok.rank ready.budget
    width.1 (Real.sq_sqrt (Rat.cast_nonneg.mpr hq.le)).symm low dep
    (by unfold Pick.k at base; omega) proj.cut_eq corr
  have hit := Front.matrix_call hA (Shear.order d m) _ hq hδ tol reps hj bits red width mass sample
  rw [forest_law, eventProb_compl, eventProb_map]
  apply sub_le_comm.mp
  refine hit.trans (eventProb_mono _ ?_)
  intro x hx us net
  exact Lists.finish_good A t q margin hA hq hδ tol width mass net hx.2.1 hx.2.2

end
end CVPRelease.Forest
