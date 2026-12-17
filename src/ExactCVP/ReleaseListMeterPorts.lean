import ExactCVP.ReleaseListMeterBoundary

/-! # Signed cache inputs and a zero-label accepted pair -/

namespace CVPRelease.ListMeter.Boundary

open Spec (Basis Coeff cvpBits)
open ListSpine (desc)
open FuelRate.Boundary (line)

/-- The underlying fraction type also admits two negative words. The
canonical list descriptor itself uses natural numbers for these fields. -/
theorem signed_cache (t : Fin 2 → ℚ) :
    let A := WindowStep.testA
    let w := (cvpBits A t).length + 66
    SpineRise.ratio SpineRAM.seed = SpineRAM.small ∧
    WindowStep.inputBits (LevelReuse.prepare A t) SpineRAM.seed ≤ LayerPrice.expanded w := by
  intro A w
  have data := LayerPrice.DataFits.of_wire WindowStep.test_full t
    (show (cvpBits A t).length ≤ w from Nat.le_add_right ..)
  have fit : SpineRise.Fits 66 SpineRAM.seed := ⟨by decide,by decide⟩
  have le : 66 ≤ w := Nat.le_add_left ..
  exact ⟨SpineRAM.seed_value,(cache_input WindowStep.test_full data (p:=SpineRAM.seed)
    ⟨fit.num.trans le,fit.den.trans le⟩).2⟩

def third : Fin 1 → ℚ := fun _ => ⟨1,3,by decide,by decide⟩

theorem line_independent : LinearIndependent ℚ line.col := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have eq := congrFun hf 0
  rw [Fin.sum_univ_one] at eq
  change f 0 * (1 : ℚ) = 0 at eq
  rw [Fin.eq_zero i]
  exact (mul_one _).symm.trans eq

theorem first_pair : (1,1024) ∈ GridRAM.output line := by
  have mem : Grid.matrixWidth line 0 ∈ Grid.matrixGrid line := by
    rw [Grid.matrixGrid,Grid.mem_grid]
    exact ⟨0,Nat.zero_le _,rfl⟩
  exact List.mem_map.mpr ⟨_,mem,by decide⟩

theorem query_scales :
    Twice.inputDen line third = 3 ∧
    Twice.inputDen line (FuelRate.query line third (fun _ => true) false) = 6 ∧
    Twice.inputDen line (FuelRate.query line third (fun _ => true) true) = 2 := by
  have scale (t : Fin 1 → ℚ) : Twice.inputDen line t = (t 0).den := by
    simp only [Twice.inputDen_eq,CVPBase.Distance.denominator,Fin.prod_univ_one]
    exact Nat.mul_one _
  have point : third 0 = 1/3 := by
    have h := Rat.num_div_den (third 0)
    exact h.symm.trans (by norm_num [third])
  have one : line 0 0 = 1 := rfl
  simp only [scale,FuelRate.query,ActualTags.queries_eq]
  norm_num [Twice.shifted,Matrix.mulVec,dotProduct,Fin.sum_univ_one,ActualTags.bitLift,one,point]

/-- At rank one both cuts are allowed for this schedule. Both sides
retain the 1024 divisor of the raw zero margin. The two shifted targets
are -1/6 and -1/2, so reusing the unshifted denominator 3 would fail. -/
theorem zero_labels (site : FuelRate.Site) (us : List (Coeff 1)) (H g a : ℕ) :
    let c : CVP.Parameters.Schedule := ⟨1,2⟩
    let u : Grid.Width := (1,1024)
    let x := direct site line third c us u
    let y := warm site line third c us u u (fun _ => true) false
    let z := warm site line third c us u u (fun _ => true) true
    let q := GridSolve.decode u
    let L := (cvpBits line third).length
    Accepted x q 0 L ∧ Accepted y q 0 L ∧ Accepted z q 0 L ∧
    y.b = 0 ∧ z.b = 0 ∧ y.q = 1024 ∧ z.q = 1024 ∧
    (desc x H g a).D = 3 ∧ (desc y H g a).D = 6 ∧ (desc z H g a).D = 2 := by
  intro c u x y z q L
  have input := InputBounds.input line_independent third
  have before := input.beforeTables (input.state (fun _ => []) 0)
  have cold : u ∈ FuelRate.scales line (CVP.Parameters.cold c 1) :=
    List.mem_filter.mpr ⟨first_pair,decide_eq_true (by
      rw [show 16 * CVP.Parameters.cold c 1 = 0 by unfold c; decide]
      exact Nat.zero_le _)⟩
  have hot : u ∈ FuelRate.scales line (CVP.Parameters.hot c 1) :=
    List.mem_filter.mpr ⟨first_pair,decide_eq_true (by
      rw [show 16 * CVP.Parameters.hot c 1 = 0 by unfold c; decide]
      exact Nat.zero_le _)⟩
  have pair := warm_raw (c:=c) before first_pair hot site us (fun _ => true)
  have zero : ActualTags.tolerance c 1 (GridSolve.decode u) = 0 := by
    rw [ActualTags.tolerance_eq,show CVP.Parameters.labels c 1 = 0 by unfold c; decide,
      Nat.cast_zero,zero_mul]
  rw [zero] at pair
  have b : ((CVP.Parameters.labels c 1 * u.1 : ℕ) : ℤ) = 0 := by unfold c u; decide
  refine ⟨direct_raw (c:=c) before cold site us,pair false,pair true,b,b,rfl,rfl,?_⟩
  simp only [desc,x,y,z,direct,warm,request,query_scales.1,query_scales.2.1,query_scales.2.2]
  decide

#print axioms signed_cache
#print axioms line_independent
#print axioms first_pair
#print axioms query_scales
#print axioms zero_labels

end CVPRelease.ListMeter.Boundary
