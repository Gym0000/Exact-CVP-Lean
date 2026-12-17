import ExactCVP.ReleaseInputBoundsPlans
import ExactCVP.ReleaseInputBoundsRate

/-!
# From the public law to all inputs of the first recursive table

The path witness is recovered from the actual law. The same estimates
also hold universally for every supported history and for every prefix.
-/

namespace CVPRelease.InputBounds

open Spec (Basis Coeff cvpBits)
open CVPBase
open CVP.Parameters (Cost Schedule cold hot)
open LinftySVP.Algorithm (Program)
open RationalChart (projectOff)
open ActualTags (queries tolerance)
open Spine (Fits)

variable {m n L k : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {s : LLLState m n} {S : Program} {U : Cost} {x : Greedy.Tapes n}

/-- Retain exactly the batches already drawn. -/
def takeBatches (x : Greedy.Tapes n) (k : ℕ) : Greedy.Tapes n :=
  fun i => if i.val < k then x i else []

theorem takeBatches_succ (x : Greedy.Tapes n) (i : Fin n) :
    Greedy.record (takeBatches x i.val) i (x i) = takeBatches x (i.val+1) := by
  funext j
  rw [Greedy.record]
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, takeBatches, ite_eq_left (Nat.lt_succ_self _)]
  · rw [Function.update_of_ne hj, takeBatches, takeBatches]
    have ne : j.val ≠ i.val := fun e => hj (Fin.ext e)
    simp only [show j.val < i.val + 1 ↔ j.val < i.val by omega]

/-- Pointwise supported tapes have positive joint support, with precisely
the correct adaptive query at each earlier cut. -/
theorem Realized.batches (hx : Realized B S U x) (hk : k ≤ n) :
    takeBatches x k ∈ (Greedy.history B (Driver.rounds n) S U k).support := by
  induction k with
  | zero =>
    rw [Greedy.history, PMF.mem_support_pure_iff]
    funext i
    exact ite_eq_right (Nat.not_lt_zero _)
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    have old := ih (Nat.le_of_lt hk)
    have eq : Greedy.query B (takeBatches x k) i = Greedy.query B x i := by
      have same : Greedy.replay B (takeBatches x k) k = Greedy.replay B x k :=
        Greedy.replay_congr B fun j hj => ite_eq_left hj
      rw [Greedy.query, Greedy.query, same]
    rw [Greedy.history_succ B i, PMF.mem_support_bind_iff]
    refine ⟨_, old, (PMF.mem_support_map_iff ..).mpr ⟨x i, ?_, takeBatches_succ x i⟩⟩
    rw [eq]
    exact (SVPBoost.tapes_support _).mpr (hx i)

theorem history_iff :
    x ∈ (Greedy.history B (Driver.rounds n) S U n).support ↔ Realized B S U x := by
  refine ⟨fun hx i => Greedy.tape_support B x i _ S U hx, fun hx => ?_⟩
  have eq : takeBatches x n = x := funext fun i => ite_eq_left i.isLt
  exact eq ▸ hx.batches (le_refl n)

/-- The cut index is used only for the stage invariant. All numerical
bounds are evaluated at the same original length. -/
structure BeforeTables (B : Basis m n) (t : Fin m → ℚ) (s : LLLState m n) (L k : ℕ) : Prop where
  original : Input B t L
  state : StateBounds B s L k
  grid : GridBounds s.basis L
  targets : Targets s.basis t L
  tables : Tables s.basis t L
  movement : Movement s.basis L

theorem Input.beforeTables (h : Input B t L) (st : StateBounds B s L k) :
    BeforeTables B t s L k := by
  have grid := grid_bounds h.rows h.cols st.wire
  have targets := h.targets st
  exact ⟨h, st, grid, targets, h.tables st grid targets, h.movement st⟩

theorem prefix_inputs (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (hk : k ≤ n)
    (hs : s ∈ (Greedy.prefixLaw B (Driver.rounds n) S U k).support) :
    BeforeTables B t s (cvpBits B t).length k :=
  (input hB t).beforeTables (prefix_state hB t hk hs)

theorem all_histories (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support) :
    History B S U x (cvpBits B t).length ∧
      ∀ k, BeforeTables B t (Greedy.replay B x k) (cvpBits B t).length k := by
  have path := history_bounds hB t hx
  exact ⟨path, fun k => (input hB t).beforeTables (path.states k)⟩

/-- Output bounds and a jointly supported transcript of all the calls. -/
structure Bounds (B : Basis m n) (t : Fin m → ℚ) (S : Program) (U : Cost)
    (s : LLLState m n) (L : ℕ) : Prop extends BeforeTables B t s L n where
  output : Greedy.Output B s
  path : ∃ x ∈ (Greedy.history B (Driver.rounds n) S U n).support,
    Greedy.replay B x n = s ∧ History B S U x L

/-- Main support theorem. The target is arbitrary, including its residual
orthogonal to the column span. Neither a solver contract nor a schedule
condition is needed. -/
theorem of_support (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hs : s ∈ (Greedy.law B (Driver.rounds n) S U).support) :
    Bounds B t S U s (cvpBits B t).length := by
  obtain ⟨x, rfl, hist⟩ := replay_bounds hB t hs
  exact ⟨(input hB t).beforeTables (hist.states n), Greedy.replay_output B x hB,
    x, history_iff.mpr hist.realized, rfl, hist⟩

/-- The cold and warm calls in a single nested scan, with the savings
from both actual cut filters. No mutual ordering of the widths is needed. -/
theorem BeforeTables.pair (h : BeforeTables B t s L k) (c : Schedule) {u v : ℚ}
    (hu : u ∈ GridSolve.positions s.basis (cold c n))
    (hv : v ∈ GridSolve.positions s.basis (hot c n)) (w : Fin n → Bool) :
    n - (Projector.step s.basis u n).cut.val + 16 * cold c n ≤ n ∧
    n - (Projector.step s.basis v n).cut.val + 16 * hot c n ≤ n ∧
    TableInput s.basis t u RationalChart.Exact.zero L ∧
    TableInput s.basis (queries s.basis t w).1 v (tolerance c n u) L ∧
    TableInput s.basis (queries s.basis t w).2 v (tolerance c n u) L := by
  have iu := (List.mem_filter.mp hu).1
  have iv := (List.mem_filter.mp hv).1
  exact ⟨(h.grid.position hu).2, (h.grid.position hv).2, h.tables.direct u iu,
    h.tables.warm c w u iu v iv⟩

/-- Half of an integral lattice point projects to zero at the full cut. -/
theorem project_shift (A : Basis m n) (y : Fin m → ℚ) (z : Coeff n) :
    projectOff A n (Twice.shifted A y z) = projectOff A n y := by
  let p := (2 : ℚ)⁻¹ • latticeMap A z
  have mem : p ∈ rationalSpan (columnLattice A) :=
    Submodule.smul_mem _ _ (mem_rationalSpan (mem_columnLattice.mpr ⟨z, rfl⟩))
  have zero := (ProjectionBits.full_cut A p).2.mpr mem
  have eq : Twice.shifted A y z = y - p := by
    funext i
    simp only [Twice.shifted, Pi.sub_apply, p, Pi.smul_apply, smul_eq_mul,
      latticeMap_apply, div_eq_mul_inv, mul_comm]
  rw [RationalChart.projectOff_eq] at zero
  rw [eq, RationalChart.projectOff_eq, map_sub, zero, sub_zero, RationalChart.projectOff_eq]

/-- Exact residuals and their widths when every column has been removed.
In particular the first residual remains nonzero for an off-span target. -/
theorem BeforeTables.full_cut (h : BeforeTables B t s L k) (w : Fin n → Bool) :
    let left := projectOff s.basis n (queries s.basis t w).1
    let right := projectOff s.basis n (queries s.basis t w).2
    left = projectOff B n t ∧ right = 0 ∧
    (left = 0 ↔ t ∈ rationalSpan (columnLattice B)) ∧
    ∀ i, Fits (W L) (left i) ∧ Fits (W L) (right i) := by
  intro left right
  have l : left = projectOff B n t := by
    unfold left
    rw [ActualTags.queries_eq, project_shift, RationalChart.projectOff_eq,
      RationalChart.projectOff_eq, prefixLattice_of_le _ le_rfl, prefixLattice_of_le _ le_rfl,
      h.state.stage.represents.same]
  have r : right = 0 := by
    unfold right
    rw [ActualTags.queries_eq, project_shift, RationalChart.projectOff_eq, map_zero]
  obtain ⟨a, b⟩ := h.targets.warm w
  exact ⟨l, r, by rw [l]; exact (ProjectionBits.full_cut B t).2,
    fun i => ⟨a.projection.target n le_rfl i, b.projection.target n le_rfl i⟩⟩

#print axioms takeBatches
#print axioms takeBatches_succ
#print axioms Realized.batches
#print axioms history_iff
#print axioms Input.beforeTables
#print axioms prefix_inputs
#print axioms all_histories
#print axioms of_support
#print axioms BeforeTables.pair
#print axioms project_shift
#print axioms BeforeTables.full_cut

end CVPRelease.InputBounds
