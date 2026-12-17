import ExactCVP.ReleaseRootDigitsSharp
import ExactCVP.ReleaseRootDigitsProgram

/-!
# Empty dimensions, zero shear, and the attaining instance
-/

namespace CVPRelease.RootDigits

open CVP CVP.Parameters CVP.IntegerAveraging
open Spec (Basis Coeff)

variable {m d r n a R Y W V : ℕ} {t : Fin m → ℚ} {Q : ℚ}

/-- At zero shear and cut zero even a single additional bit is unnecessary.
This covers duplicates and the empty categorical fallback. -/
theorem zero_cut {A : Basis m (15*0+r)} {xs : Child A Q n} {zs : List (Coeff (15*0+r))}
    (cut : (Projector.step A Q n).cut.val = 0) (hy : Rows Y xs)
    (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support) : Rows Y zs := by
  obtain ⟨x, rfl⟩ := support_iff.mp hz
  have marks := TotalWidth.zero_cut_reader A (Nat.le_of_lt_succ (Projector.step A Q n).cut.isLt)
    cut t Q n (Projector.step A Q n).index (Forest.depth A Q n+1) xs hy.strict
  have h := ForestBound.matrixRoots_bounds (Shear.order 0 r) (Forest.depth A Q n)
    a (padding n) R (sampler A t Q n xs).read (W := Y) marks x
  exact fun z he j => Nat.size_le.mpr (h.2.2 z he j)

/-- With a full cut there is no incoming coefficient field, even for
a long, nonempty list of zero-dimensional rows. -/
theorem full_cut {A : Basis m (15*d+r)} {xs : Child A Q n} {zs : List (Coeff (15*d+r))}
    (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n)
    (cut : (Projector.step A Q n).cut.val = 15*d+r)
    (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support) :
    FinishRate.rowWidth xs = 0 ∧
      Rows (increment m (15*d+r) n W V (Forest.depth A Q n+1)) zs := by
  have hy : Rows 0 xs := by
    intro _ _ j
    have h := j.isLt
    omega
  have out := (forest full ha ht pos hv hn hy hz).2
  rw [Nat.zero_add] at out
  exact ⟨Nat.eq_zero_of_le_zero (rows_iff.mp hy), out⟩

/-- No columns at all, with arbitrary ambient dimension, data and child
multiplicity. The supported table need not be empty. -/
theorem zero_rank {A : Basis m (15*0+0)} {xs : Child A Q n} {zs : List (Coeff (15*0+0))}
    (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support) :
    FinishRate.rowWidth xs = 0 ∧ FinishRate.rowWidth zs = 0 ∧ ∀ z ∈ zs, z = 0 := by
  have hy : Rows 0 xs := fun _ _ i => (Nat.not_lt_zero i.val
    (i.isLt.trans_le (Nat.sub_le ..))).elim
  have out := zero_cut (Projector.step_empty A Q n).1 hy hz
  exact ⟨Nat.eq_zero_of_le_zero (rows_iff.mp hy), Nat.eq_zero_of_le_zero (rows_iff.mp out),
    fun z _ => funext fun i => Fin.elim0 i⟩

/-- At ambient and column dimension zero the input field width is zero.
The positivity and variance requirements are witnessed by the unit scale. -/
theorem empty_dimensions (A : Basis 0 (15*0+0)) (t : Fin 0 → ℚ) (hn : 0 < n)
    (xs : Child A 1 n) :
    LevelBits.inputWidth A t = 0 ∧
    ∀ zs ∈ (Forest.forest A t 1 RecPlan.fair n a R xs).support,
      Rows (budget 0 0 n 0 1) zs ∧ FinishRate.rowWidth zs = 0 := by
  have ha : ∀ u j, Spine.Fits 0 (A u j) := fun u => Fin.elim0 u
  have ht : ∀ u, Spine.Fits 0 (t u) := fun u => Fin.elim0 u
  have full : LinearIndependent ℚ A.col := Fintype.linearIndependent_iff.mpr fun _ _ i => Fin.elim0 i
  refine ⟨Nat.eq_zero_of_le_zero (LevelBits.inputWidth_le_iff.mpr ⟨ha,ht⟩), ?_⟩
  intro zs hz
  obtain ⟨zero, out, _⟩ := zero_rank hz
  have h := uniform full ha ht zero_lt_one (by unfold Spine.Fits; decide : Spine.Fits 1 1)
    hn (rows_iff.mpr zero.le) hz
  rw [Nat.zero_add (budget 0 (15*0+0) n 0 1)] at h
  exact ⟨h, out⟩

namespace Witness

/-- Column 1 disproves reduction at the first column. -/
theorem unreduced : ¬ Projector.Reduced diagonal := by
  let z : Coeff (15*1+6) := Pi.single 1 1
  have nz : z ≠ 0 := by
    intro h
    have bad := congrFun h 1
    simp [z] at bad
  have value : CVPBase.latticeMap diagonal z = Pi.single 1 1 := by
    have cast : (fun i => (z i : ℚ)) = Pi.single 1 1 := by
      funext i
      simp [z, Pi.single_apply]
    rw [CVPBase.latticeMap_apply, cast, Matrix.mulVec_single_one]
    funext i
    by_cases e : i = 1
    · subst i
      norm_num [diagonal, RationalChart.Exact.integer_eq]
    · simp [diagonal, e, RationalChart.Exact.zero_eq]
  intro red
  have bad : Projector.squares diagonal 0 ≤
      4 * CVPBase.Distance.squared (Projector.image diagonal 0) 0 z := red 0 z nz
  have score : CVPBase.Distance.squared diagonal 0 z =
      CVPBase.latticeMap diagonal z ⬝ᵥ CVPBase.latticeMap diagonal z := by
    simp only [CVPBase.Distance.squared, CVPBase.latticeMap_apply, Matrix.mulVec,
      dotProduct, Pi.zero_apply, sub_zero, sq]
  rw [Projector.image_zero, first_length, score, value, single_one_dotProduct, Pi.single_eq_same] at bad
  norm_num at bad

/-- The empty child can actually be returned by the recursive constructor.
The final forest can then emit a singleton, even at this unreduced basis. -/
theorem empty_program (t : Fin 21 → ℚ) (a b : ℕ) :
    [] ∈ (RecPlan.build RecPlan.fair 1 (b+Regime.logarithm 1) diagonal t 1).support ∧
    [0] ∈ (Forest.program diagonal t 1 RecPlan.fair 1 a 1 b).support := by
  have mem : [] ∈ (RecPlan.build RecPlan.fair 1 (b+Regime.logarithm 1) diagonal t 1).support :=
    RecursiveWidth.empty_mem_support_iff.mpr (by rw [cut_zero]; decide)
  exact ⟨mem, (PMF.mem_support_bind_iff ..).mpr ⟨[], mem, vacant_hit t a⟩⟩

/-- The singleton zero vector is a nonempty child with zero magnitude
width. Its categorical segment is present, unlike the empty child. -/
theorem zero_child (t : Fin 21 → ℚ) (a : ℕ) :
    let xs : Child diagonal 1 1 := [0]
    FinishRate.rowWidth xs = 0 ∧ (sampler diagonal t 1 1 []).count = 0 ∧
      0 < (sampler diagonal t 1 1 xs).count ∧
      [0] ∈ (Forest.forest diagonal t 1 RecPlan.fair 1 a 1 xs).support := by
  intro xs
  have rows : Rows 0 xs := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact fun _ => Nat.zero_le _
  have out := (signed_hit t a 0).1
  have zero : Shear.applyT ones 24 (fun _ => 0) = 0 := by
    rw [Shear.applyT_eq]
    exact Matrix.mulVec_zero _
  rw [zero] at out
  refine ⟨Nat.eq_zero_of_le_zero (rows_iff.mp rows), rfl, ?_, out⟩
  have h := RecursiveWidth.singleton_bits diagonal
    (Nat.le_of_lt_succ (Projector.step diagonal 1 1).cut.isLt) t zero_lt_one 1
    (Projector.step diagonal 1 1).index (Forest.depth diagonal 1 1+1) 0
  exact lt_of_lt_of_le (by decide : 0 < (1^3+2)*(1+1^3+3))
    ((Nat.le_add_right ..).trans h.ge)

/-- Exact lower bound on the change in the maximum signed or magnitude
width. The construction works at every positive input width. -/
theorem three_more (t : Fin 21 → ℚ) (a k : ℕ) :
    ∃ xs : Child diagonal 1 1, FinishRate.rowWidth xs = k+1 ∧
      ∃ zs ∈ (Forest.forest diagonal t 1 RecPlan.fair 1 a 1 xs).support,
        FinishRate.rowWidth xs + 3 ≤ FinishRate.rowWidth zs := by
  let xs : Child diagonal 1 1 := [fun _ => -((2:ℤ)^k)]
  obtain ⟨rows, z, mem, _, left, _⟩ := sharp t a k
  have eq : FinishRate.rowWidth xs = k+1 := by
    refine le_antisymm (rows_iff.mp rows) ?_
    let i : Fin (15*1+6-(Projector.step diagonal 1 1).cut.val) := ⟨0, by rw [cut_zero]; decide⟩
    have h : (-((2:ℤ)^k)).natAbs.size ≤ FinishRate.rowWidth xs :=
      (rows_iff.mpr (le_refl (FinishRate.rowWidth xs))) _ List.mem_cons_self i
    simpa only [Int.natAbs_neg, Int.natAbs_pow, show (2:ℤ).natAbs = 2 from rfl, Nat.size_pow] using h
  refine ⟨xs, eq, [z], mem, ?_⟩
  rw [eq]
  exact left.ge.trans ((rows_iff.mpr (le_refl (FinishRate.rowWidth [z]))) z List.mem_cons_self 0)

end Witness

#print axioms zero_cut
#print axioms full_cut
#print axioms zero_rank
#print axioms empty_dimensions
#print axioms Witness.unreduced
#print axioms Witness.empty_program
#print axioms Witness.zero_child
#print axioms Witness.three_more

end CVPRelease.RootDigits
