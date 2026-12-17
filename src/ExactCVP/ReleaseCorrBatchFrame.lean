import ExactCVP.ReleaseCorrBatchRun

/-! # Reusable descriptor and both physical frames at all clock prefixes -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State Memory run space)
open LinftySVP.Algorithm.Structured (SameOutside)
open Spec (Coeff)
open Correction (count)

variable {m n p q k j : ℕ} {d : Params m n} {P : Program} {s z y : State}
    {xs : List (Coeff n)} {u v : Memory}

theorem resident_registers (first : d.resident u) (last : d.resident v) :
    ∀ i, 18 ≤ i → i ≤ 28 → v i = u i := by
  obtain ⟨_, h⟩ := first.ready
  obtain ⟨_, g⟩ := last.ready
  have a := h.input.source
  have b := g.input.source
  intro i lo hi
  interval_cases i
  · exact b.header.rows.trans a.header.rows.symm
  · exact b.header.cols.trans a.header.cols.symm
  · exact b.header.matrix.trans a.header.matrix.symm
  · exact b.header.target.trans a.header.target.symm
  · exact b.header.coeff.trans a.header.coeff.symm
  · exact b.header.stride.trans a.header.stride.symm
  · exact b.pointAddr.trans a.pointAddr.symm
  · exact b.movesAddr.trans a.movesAddr.symm
  · exact b.header.table.trans a.header.table.symm
  · exact b.header.length.trans a.header.length.symm
  · exact last.fuel.trans first.fuel.symm

namespace Execution

variable (r : Execution d P p q xs s z k)
include r

theorem registers : ∀ i, 18 ≤ i → i ≤ 28 → z.mem i = s.mem i :=
  resident_registers (d := d) r.start r.ready

theorem count_le : (d.survivors xs).length ≤ d.N :=
  (List.length_filterMap_le ..).trans r.length.le

theorem end_out : q+(d.survivors xs).length*n ≤ d.base :=
  (Nat.add_le_add_left (Nat.mul_le_mul_right n (r.count_le.trans r.length.ge)) q).trans
    r.buffers.outputEnd

theorem frame_both (le : j ≤ k) (hy : y ∈ (run P j s).support) :
    SameOutside (d.footprint q ((d.survivors xs).length*n)) s.mem y.mem ∧
    (∀ i, 30 ≤ i → i < d.base → (i < 103 ∨ 113 ≤ i) → i ≠ 256 →
      (i < q ∨ q+(d.survivors xs).length*n ≤ i) → y.mem i = s.mem i) ∧
    ∀ i, d.cp+n ≤ i → y.mem i = s.mem i := by
  have keep := r.writes.frame j le y hy
  exact ⟨keep, fun i lo hi bank ctrl away => keep i (gap_free r.start lo hi bank ctrl away),
    fun i hi => keep i (high_free r.start hi r.end_out)⟩

/-- The backing descriptor, header arguments and entire source table
are stable even while correction borrows the low working registers. -/
theorem fixed (le : j ≤ k) (hy : y ∈ (run P j s).support) :
    (∀ b ≤ 7, y.mem (d.base+count d.us+b) = s.mem (d.base+count d.us+b)) ∧
    Args p xs.length q y.mem ∧ Rows y.mem p xs := by
  have gap := (r.frame_both le hy).2.1
  have room := r.start.spill
  have low := r.start.high
  have high := r.start.lower
  have top := r.end_out
  have lo := r.buffers.output
  have pin := r.buffers.input
  have pend := r.buffers.inputEnd
  have sep := r.buffers.apart
  have out := Nat.mul_le_mul_right n (r.count_le.trans r.length.ge)
  obtain ⟨_, orig⟩ := r.start.ready
  have fit := orig.high
  have arg (i : ℕ) (hi : i ≤ 102) (li : 100 ≤ i) : y.mem i = s.mem i :=
    gap i (by omega) (by omega) (.inl (by omega)) (by omega) (.inl (by omega))
  refine ⟨?_, ⟨(arg 100 (by decide) le_rfl).trans r.args.input,
    (arg 101 (by decide) (by decide)).trans r.args.length,
    (arg 102 le_rfl (by decide)).trans r.args.output⟩, r.input.keep ?_⟩
  · intro b hb
    apply r.writes.frame j le y hy
    rw [Params.mem_footprint, Params.arena, CorrFrame.footprint,
      Finset.mem_insert, CorrFrame.mem_body]
    omega
  · intro i li hi
    exact gap _ (by omega) (by omega) (.inr (by omega)) (by omega) (by omega)

theorem supported : z ∈ (run P k s).support := by rw [r.law]; simp

theorem descriptor : ∀ b ≤ 7, z.mem (d.base+count d.us+b) = s.mem (d.base+count d.us+b) :=
  (r.fixed le_rfl r.supported).1

theorem preserved : Args p xs.length q z.mem ∧ Rows z.mem p xs :=
  (r.fixed le_rfl r.supported).2

/-- Every path of every prefix fits the same charged budget. The
incoming peak may be smaller than the size of its memory. -/
theorem during (le : j ≤ k) (hy : y ∈ (run P j s).support) :
    y.halted = false ∧ s.time ≤ y.time ∧ y.time ≤ s.time + d.time ∧
    y.peak ≤ max s.peak (space s.mem) + 2*d.time := by
  obtain ⟨w, hw, rest⟩ := LinftySVP.Algorithm.run_support_extend P s y le hy
  rw [r.law, PMF.mem_support_pure_iff] at hw
  subst w
  obtain ⟨time, peak⟩ := FasterSVP.RAM.run_mono P _ y z rest
  have start := (FasterSVP.RAM.run_mono P _ s y hy).1
  refine ⟨?_, start, time.trans r.time, peak.trans (r.peak.trans ?_)⟩
  · cases stop : y.halted with
    | false => rfl
    | true =>
      rw [LinftySVP.Algorithm.run_halted P _ _ stop, PMF.mem_support_pure_iff] at rest
      have live := r.live
      rw [rest, stop] at live
      contradiction
  · have := r.time
    omega

theorem dense :
    let ys := CleanList.survivors d.B d.t d.us xs d.cap
    z.mem 107 = ↑ys.length ∧ z.mem 106 = ↑(q+ys.length*n) ∧ Rows z.mem q ys := by
  rw [CleanList.survivors_eq]
  exact ⟨r.after.count, r.after.dest, r.output⟩

end Execution
end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.Execution.frame_both
#print axioms CVPRelease.CorrBatch.Execution.fixed
#print axioms CVPRelease.CorrBatch.Execution.during
#print axioms CVPRelease.CorrBatch.Execution.dense
