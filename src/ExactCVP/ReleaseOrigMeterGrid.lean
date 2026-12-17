import ExactCVP.ReleaseOrigMeterRate

/-!
# Supplying the nominal fields from the grid

The raw pair is taken from the filtered list of integer squares. The child
width follows by pushing the support witness back through the erasure of
the joint history. No actual builder run or table traversal is assumed.
-/

namespace CVPRelease.OrigMeter

open RootReturn (Data)
open ListSpine (variance Entry RootBudget)
open SpineLaw (erase confidence finalTable)
open SpineBudget (backwards backwards_law residual increment coefficients)
open InputBounds (TableInput W)
open LinftySVP.Algorithm (State Program)
open CVP.Parameters (HasRate)

variable {m n L H g G grow U : ℕ} {D : Data m n} {s : State} {P : Program}
  {margin : ℚ} {B : Spec.Basis m n} {t : Fin m → ℚ} {x : Greedy.Tapes n}

/-- A table input controls the actual child in the support of the typed
law, even when the history representation used by the budget is untyped. -/
theorem child_of_table (ok : Allowed D) (hm : m ≤ L)
    (table : TableInput D.A D.t (variance D) margin L) :
    ChildFields D (residual n D.d * increment n L) := by
  let back := backwards D.A (variance D)
  have ag := backwards_law D.A D.t table.scale.positive
  have fields := fun z hz => SpineBudget.frame_fields hm table ag (g := z) hz
  intro C mem
  apply Signed.of_erased
  have live : erase C ∈ (finalTable RecPlan.fair D.A D.t (confidence n) back).support := by
    rw [ag.live]
    exact (PMF.mem_support_map_iff ..).mpr ⟨C,mem,rfl⟩
  rw [← SpineLaw.top_joint] at live
  obtain ⟨hist,hm',eq⟩ := (PMF.mem_support_map_iff ..).mp live
  rw [← eq]
  exact (SpineBudget.tape_bounds ag ok fields hm').1

def gridWidth (n L : ℕ) := W L + coefficients n L

theorem gridWidth_rate : HasRate gridWidth 0 :=
  InputBounds.W_rate.add SpineBudget.coefficients_rate

/-- The reduced rational in TableInput cannot replace the last two
hypotheses here. They constrain the incoming physical representation. -/
theorem table_fields (ok : Allowed D) (hm : m ≤ L)
    (table : TableInput D.A D.t (variance D) margin L)
    (num : D.x.size ≤ W L) (den : D.y.size ≤ W L) :
    Fields D (gridWidth n L) ∧ ChildFields D (gridWidth n L) := by
  have widen : W L ≤ gridWidth n L := Nat.le_add_right ..
  have coeff : residual n D.d * increment n L ≤ gridWidth n L :=
    (Nat.mul_le_mul_right _ ((Nat.sub_le n (16*D.d)).trans (Nat.le_succ n))).trans
      (Nat.le_add_left ..)
  exact ⟨Fields.of_wire table.independent (table.target.length.trans widen)
    (num.trans widen) (den.trans widen),
    fun C mem => (child_of_table ok hm table C mem).mono coeff⟩

/-- Actual unnormalized pair retained by the RAM filter. -/
def OnGrid (D : Data m n) : Prop :=
  (D.x,D.y) ∈ GridFilter.accepted D.A D.d (GridRAM.output D.A)

/-- The original target and both signed shifts are priced by the same scalar. -/
def TargetOf (D : Data m n) (t : Fin m → ℚ) : Prop :=
  D.t = t ∨ ∃ tag, D.t = (ActualTags.queries D.A t tag).1 ∨
    D.t = (ActualTags.queries D.A t tag).2

theorem OnGrid.facts (raw : OnGrid D) :
    Allowed D ∧ (D.x,D.y) ∈ Grid.squares (Grid.matrixGrid D.A) ∧
    variance D ∈ GridSolve.widths D.A := by
  obtain ⟨pair,keep⟩ := List.mem_filter.mp raw
  have eq : variance D = GridSolve.decode (D.x,D.y) := GridFilter.fraction_val (D.x,D.y)
  refine ⟨?_,pair,List.mem_map.mpr ⟨_,pair,eq.symm⟩⟩
  rw [Allowed,eq]
  exact keep

theorem OnGrid.sizes (raw : OnGrid D) (hm : m ≤ L) (hn : n ≤ L)
    (wire : (Spec.svpBits D.A).length ≤ InputBounds.basisWire L) :
    D.x.size ≤ W L ∧ D.y.size ≤ W L := by
  have high : 142 * InputBounds.base L ^ 9 ≤ W L :=
    InputBounds.power_le_W L (by decide) (by decide)
  obtain ⟨num,den⟩ := InputBounds.square_fields hm hn wire raw.facts.2.1
  exact ⟨num.trans high,den.trans high⟩

/-- Arbitrary greedy tapes, including losing replays. The source wire
length measures both the matrix and the unshifted target. -/
theorem replay_fields (full : LinearIndependent ℚ B.col) (eq : D.A = SpineBudget.basis B x)
    (target : TargetOf D t) (raw : OnGrid D) :
    let l := (Spec.cvpBits B t).length
    Fields D (gridWidth n l) ∧ ChildFields D (gridWidth n l) := by
  intro l
  have env := SpineBudget.before full t x
  have wire : (Spec.svpBits D.A).length ≤ InputBounds.basisWire l := by
    rw [eq]
    exact env.state.wire
  obtain ⟨num,den⟩ := raw.sizes env.original.rows env.original.cols wire
  have member := raw.facts.2.2
  rw [eq] at member
  have src := env.tables.direct _ member
  have shift : InputBounds.Target (SpineBudget.basis B x) D.t l := by
    rcases target with e | ⟨tag,e | e⟩
    · rw [e]
      exact env.targets.direct
    · rw [e,eq]
      exact (env.targets.warm tag).1
    · rw [e,eq]
      exact (env.targets.warm tag).2
  have table : TableInput D.A D.t (variance D) RationalChart.Exact.zero l := by
    rw [eq]
    exact ⟨src.independent,src.basis,shift,src.scale,src.marginNonneg,src.marginFits,
      env.original.plan env.state shift src.scale⟩
  exact table_fields raw.facts.1 env.original.rows table num den

theorem rootBudget_grid (h : Entry D H g G s) (full : LinearIndependent ℚ B.col)
    (eq : D.A = SpineBudget.basis B x) (target : TargetOf D t) (raw : OnGrid D)
    (tree : TreeBound h.split H g G grow P.length s.pc U) :
    let w := gridWidth n (Spec.cvpBits B t).length
    RootBudget h P grow (work n D.d D.a w (siteWidth H grow s.pc P.length) U)
      (allowance n D.d D.a w grow) := by
  obtain ⟨data,words⟩ := replay_fields full eq target raw
  exact rootBudget h raw.facts.1 data words tree

#print axioms gridWidth
#print axioms gridWidth_rate
#print axioms child_of_table
#print axioms table_fields
#print axioms OnGrid.facts
#print axioms OnGrid.sizes
#print axioms replay_fields
#print axioms rootBudget_grid

end CVPRelease.OrigMeter
