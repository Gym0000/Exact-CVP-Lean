import ExactCVP.ReleaseAuxRateFamily

/-! # Exact support width and an intrinsic proof bound -/

namespace CVPRelease.AuxRate

variable {a : Frame} {b : ℕ}

/-- The sup over the actual physical forest records exactly the scoring
data and the supported raw roots. In particular no exceptional paths
can be discarded and no bound is needed on unreachable lists. -/
theorem width_iff : a.width ≤ b ↔ a.D.width [] ≤ b ∧ Roots a b := by
  constructor
  · intro h
    have data (rs) (mem : rs ∈ a.raw.support) : a.D.width rs ≤ b :=
      (Finset.le_sup (f := a.D.width) ((AuxWalk.finite ..).mem_toFinset.mpr mem)).trans h
    constructor
    · obtain ⟨rs,mem⟩ := a.raw.support_nonempty
      have d := TabSelect.dataWidth_le_iff.mp (data rs mem)
      exact TabSelect.dataWidth_le_iff.mpr ⟨d.matrix,d.target,fun i => Fin.elim0 i,
        d.rank,d.scale,d.numerator,d.denominator⟩
    · intro rs mem x hx j
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact (TabSelect.dataWidth_le_iff.mp (data rs mem)).rows i j
  · rintro ⟨empty,all⟩
    exact (AuxWalk.width_le (x := a.args) (A := a.A) (t := a.t) (Q := a.Q)
      (xs := a.xs) (D := a.D) (W := b) all).trans (max_le empty le_rfl)

/-- A canonical choice for a single call, never computed by the RAM. -/
noncomputable def measure (a : Frame) :=
  1 + a.m + a.n + a.l + a.i + a.D.matrix.size + a.D.target.size + a.cacheBits +
    a.width + a.xs.length.size + a.pc.size + a.step.size + a.batch.count.size +
    a.batch.slots.size + a.batch.cap.size + a.f.size

theorem measure_sizes (a : Frame) : Sizes a (measure a) := by
  have cut : a.k ≤ a.l := a.hk.trans_eq a.rank_eq
  have h : a.width ≤ measure a := by unfold measure; omega
  obtain ⟨empty,roots⟩ := width_iff.mp h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,empty,?_,?_,roots,?_,?_,?_,?_,?_⟩
  all_goals unfold measure; omega

theorem Sizes.measure_le (h : Sizes a b) : measure a ≤ 16*b := by
  have := h.width
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  unfold measure
  omega

theorem measured (a : Frame) : Estimate a (measure a) := estimate (measure_sizes a)

open CVP.Parameters (Cost HasRate)

theorem measured_rate {B : Cost} (h : HasRate B 0) (f : ℕ → ℕ → Frame)
    (sizes : ∀ n L, Sizes (f n L) (B n L)) :
    HasRate (fun n L => measure (f n L)) 0 ∧
    HasRate (fun n L => Unit (measure (f n L))) 0 ∧
    HasRate (fun n L => Extra (measure (f n L))) 0 := by
  have hm : HasRate (fun n L => measure (f n L)) 0 :=
    (LinkRate.scale_rate 16 h).mono fun n L => (sizes n L).measure_le
  exact ⟨hm,Unit_rate hm,Extra_rate hm⟩

#print axioms width_iff
#print axioms measured
#print axioms measured_rate
end CVPRelease.AuxRate
