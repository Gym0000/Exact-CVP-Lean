import ExactCVP.ReleaseIssuedDraw

/-! # A closed physical path from fair bits to a canonical shortest reply -/

namespace CVPRelease.Issued.Boundary

open LinftySVP.Algorithm (Program run run_add execute)
open MatVec (Mat)
open Spec (Basis svpBits)
open Decode.Boundary (writer_trial guest tagged stored)
open CVPBase.Distance

/-- A literal writer for this specific rank-one query. -/
def unitGuest : Program := guest (tagged [true,true,false,true,false])

theorem unitShortest : Spec.Shortest (1 : Basis 1 1) ![1] := by
  constructor
  · intro eq
    have h := congrFun eq 0
    simp at h
  intro z nz
  have n0 : z 0 ≠ 0 := by
    intro hz
    apply nz
    funext i
    fin_cases i
    exact hz
  have h : (1 : ℚ) ≤ (z 0 : ℚ)^2 := by
    rw [one_le_sq_iff_one_le_abs]
    exact_mod_cast Int.one_le_abs n0
  simpa [squared, Fin.sum_univ_one] using h

/-- No solver hypothesis. The draw, the call and the live returned
coefficient are all reachable in this one fixed host. -/
theorem fromDraw :
    let H := drawHost unitGuest
    let l := (svpBits request.query).length
    ∃ j ≤ MoveDraw.ticks 1 0 + 1, ∃ t ∈ (run H j before).support,
      Ready unitGuest t ∧ ∃ T μ,
        Run H unitGuest t 257 293 294 298 1 (-1) (1 : Mat 1 1) 1 request.query T μ ∧
        ∀ y ∈ μ.support, y.state ∈ (run H (j+y.ticks) before).support ∧
          Decode.Success request.query (dst 298 l) y ∧
          Decode.observe 1 (dst 298 l) y.state.mem = some ![1] ∧
          y.state.mem 16 = -1 ∧ y.state.mem 17 = 293 ∧
          y.state.mem 293 = 1 ∧ y.state.mem (dst 298 l) = 1 ∧
          Guest.Clean (frontier 298 l) y.state.mem ∧ y.state.halted = false := by
  intro H l
  obtain ⟨_,seg,z,hz,_,pc,well,live,planned,fr⟩ := draw unitGuest
  obtain ⟨t,ret,e⟩ := restore_run unitGuest pc well live planned fr
  have reached : t ∈ (run H (z.ticks+1) before).support := by
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨z.state,seg.physical _ hz,ret.member⟩
  obtain ⟨_,_,factor,matrix,eq⟩ := e.planned
  have entry : Entry 257 293 294 298 1 (-1) (1 : Mat 1 1) 1 t.mem :=
    ⟨⟨e.args,e.left,matrix⟩,e.base,factor,e.matrix,e.bank⟩
  have rep : QueryRAM.Represents (1 : Mat 1 1) 1 (1 : Basis 1 1) := by
    intro i j
    fin_cases i
    fin_cases j
    simp
  have size : 1 ≤ l := by have := ShortBits.rank_cost request.query full; unfold l; omega
  obtain ⟨T,trial,res⟩ := writer_trial (svpBits request.query) (tagged [true,true,false,true,false])
  have bounds := trial.1
  change request.query = Rect.computeQuery (1 : Basis 1 1) (1 : Mat 1 1) at eq
  rw [eq] at bounds
  obtain ⟨μ,h⟩ := total askLayout entry (by decide) rep (by decide)
    (by rw [← eq]; exact size) e.live e.well e.site bounds
  rw [← eq] at h
  refine ⟨z.ticks+1,Nat.add_le_add_right (seg.bounded _ hz) 1,t,reached,e,T,μ,h,?_⟩
  intro y hy
  have mem : Simulation.result y ∈ (execute unitGuest (svpBits request.query) (T+1)).support := by
    rw [← h.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
  have saved : Spec.Stores y.value.guest.mem (Spec.answer ![1]) := by
    rw [show Spec.answer ![1] = [true,true,false,true,false] by decide]
    exact stored (res _ mem)
  have kept := h.retained hy
  have mat : y.state.mem 293 = 1 := (kept.right 0 0).trans (by simp)
  have written : Decode.Written request.query (dst 298 l) y.state.mem ![1] := by
    obtain ⟨_,_,_,_,_,call,rfl⟩ := h.linked
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact call.shortest full hv saved unitShortest
  have cell := (written.2.2.2.2.2 0).1
  rw [Fin.val_zero,Nat.add_zero] at cell
  refine ⟨?_,⟨![1],saved,unitShortest,written⟩,?_,kept.factor,kept.matrix,mat,cell,
    kept.clean,(h.exit hy).2.2.2.1⟩
  · rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨t,reached,h.segment.physical _ hy⟩
  · rw [Decode.observe, ite_eq_left written.1]
    exact congrArg some (funext fun i => (written.2.2.2.2.2 i).1)

#print axioms unitGuest
#print axioms unitShortest
#print axioms fromDraw

end CVPRelease.Issued.Boundary
