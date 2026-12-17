import ExactCVP.ReleaseAuxiliary

/-!
# A list from the actual child rows and a shared movement history

The row set and its ordering can depend on every movement sample. The leaf
reader uses a fresh tape whose length is determined after setup. There is no
common tape length or pointwise sampling hypothesis in the caller contract.
-/
noncomputable section
namespace CVPRelease.FromRows
open CVP CVP.FixedMoves CVP.IntegerAveraging CVP.ListCard CVP.ParityMass CVP.Parameters
open GDD.Prob RationalChart

variable {p d m k i j a n u R : ℕ} {c : CVP.Parameters.Schedule}
    (A : Spec.Basis p (15*d+m)) (hk : k ≤ 15*d+m) (t : Fin p → ℚ)
    (q δ : ℚ) (hA : LinearIndependent ℚ A.col)
    [DiscreteTopology (CommonTable.P (columnMap A) k)]
    {Θ : Type} (env : PMF Θ) (moves : Θ → List (Vec (15*d+m)))
    (rows : Θ → List (Vec (15*d+m-k)))

/-- A finite computation is selected by the actual realized history. -/
def law (n i j a R : ℕ) :=
  env.bind fun θ =>
    let w := padding n
    let r := TableReader.prepare A hk t q n i (j+1) (rows θ)
    let L := Front.totalBits d m (15*d+m) j w r.count R
    (Poisson.uniform (Front.Bits L)).map fun x =>
      Lists.finish A t q δ d a (moves θ)
        (Front.matrixRoots (Shear.order d m) j a w R r.read x)

omit [DiscreteTopology (CommonTable.P (columnMap A) k)] in
theorem length {ys} (hy : ys ∈ (law A hk t q δ env moves rows n i j a R).support) :
    ys.length ≤ 2^(a+18*d) := by
  obtain ⟨θ,_,h⟩ := (PMF.mem_support_bind_iff ..).mp hy
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  exact Lists.finish_length ..

theorem failure (ok : Regime.Valid c n) (hm : 15*d+m ≤ n)
    (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n)
    (hq : 0 < q) (hδ : 0 ≤ δ)
    (tol : Real.pi / Real.log 2 * (δ:ℝ) ≤ d*(q:ℝ))
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (proj : Next.ProjectionSpec (groupOf A) (columnMap A) (Real.sqrt (q:ℝ)) n i k)
    (depth : j+1 = 24*ell n*i)
    (reps : 32*(min (15*d+m) (a+18*d)+u) ≤ R)
    (bad : Set Θ)
    (complete : ∀ θ ∈ env.support, θ ∉ bad →
      TableReader.Complete A hk t hA (rows θ) n i (Real.sqrt (q:ℝ))) :
    eventProb (law A hk t q δ env moves rows n i j a R) {ys | Lists.Good A t δ d a ys}ᶜ ≤
      eventProb env bad + eventProb (env.map moves) {us | NetDepth.Covered A d q us}ᶜ +
        Real.exp (-(u:ℝ)) := by
  have low := proj.window.index_pos
  have hj := Auxiliary.depth ok low depth
  obtain ⟨bits,red,_⟩ := ok.level (depth.trans_le proj.window.depth_le) sched
  obtain ⟨base,cut,_⟩ := proj.initial d width.2.1
  let miss := moves ⁻¹' {xs | NetDepth.Covered A d q xs}ᶜ
  rw [eventProb_map]
  unfold law
  refine (Lists.charge_bad env _ (bad ∪ miss) _ (Real.exp_pos _).le ?_).trans
    (add_le_add_left (eventProb_union_le env bad miss) _)
  intro θ hθ hh
  have rowsOK := complete θ hθ (fun h => hh (Or.inl h))
  have covered : NetDepth.Covered A d q (moves θ) := by
    by_contra h
    exact hh (Or.inr h)
  have sample := TableReader.precise A hk t hA (rows θ) (by omega) ok.rank hm width.1
    (Real.sq_sqrt (Rat.cast_nonneg.mpr hq.le)).symm low depth
    (by unfold Pick.k at base; omega) proj.cut_eq rowsOK
  have hit := Front.matrix_call hA (Shear.order d m)
    (TableReader.prepare A hk t q n i (j+1) (rows θ)).read hq hδ tol reps hj bits red width mass sample
  rw [eventProb_compl,eventProb_map]
  apply sub_le_comm.mp
  refine hit.trans (eventProb_mono _ ?_)
  intro x hx
  exact Lists.finish_good A t q δ hA hq hδ tol width mass covered hx.2.1 hx.2.2

end CVPRelease.FromRows
