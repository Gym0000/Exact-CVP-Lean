import ExactCVP.ReleaseSvcRateBatch

/-!
# Composing the charges along one physical history

The caller supplies the actual host paths before and after each optional
call, with their prices. All pieces use the same program and carry the
entire previous RAM state forward. The final peak estimate uses the actual
elapsed time on the concatenated path.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters CVPRelease.Flow
open LinftySVP.Algorithm (Program State run run_add WellFormed peak_le_initial_plus_twice_elapsed)

/-- A supported path with a joint tick and elapsed-time allowance. -/
def Path (H : Program) (s t : State) (cost : ℕ) : Prop :=
  ∃ j ≤ cost, t ∈ (run H j s).support ∧ t.time ≤ s.time + cost

namespace Path

variable {H : Program} {s t u : State} {a b : ℕ}

theorem refl (H : Program) (s : State) : Path H s s 0 :=
  ⟨0, le_rfl, (PMF.mem_support_pure_iff ..).mpr rfl, le_rfl⟩

theorem mono (h : Path H s t a) (le : a ≤ b) : Path H s t b := by
  obtain ⟨j, bound, mem, time⟩ := h
  exact ⟨j, bound.trans le, mem, time.trans (Nat.add_le_add_left le _)⟩

theorem trans (h : Path H s t a) (g : Path H t u b) : Path H s u (a+b) := by
  obtain ⟨i, hi, first, before⟩ := h
  obtain ⟨j, hj, second, after⟩ := g
  refine ⟨i+j, Nat.add_le_add hi hj, ?_, by omega⟩
  rw [run_add]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨t, first, second⟩

/-- Concatenate the actual paths, including the empty history. -/
theorem chain {N : ℕ} (states : Fin (N+1) → State) (cost : Fin N → ℕ)
    (step : ∀ i, Path H (states i.castSucc) (states i.succ) (cost i)) :
    Path H (states 0) (states (Fin.last N)) (∑ i, cost i) := by
  induction N with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact refl H (states 0)
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    exact (step 0).trans (ih (fun i => states i.succ) (fun i => cost i.succ)
      (fun i => step i.succ))

end Path

namespace Batch

variable {c : CVP.Parameters.Schedule} {b : Limits} {n L : ℕ}
    {H S : Program} {T : Cost} (z : Batch c b n L)

/-- A skipped interval is the identity. At an issued site this records
a supported return of the placed code with the original observation clock. -/
def CallPath (H S : Program) (T : Cost) (i : Fin z.count) (s t : State) : Prop :=
  match NetTape.prepare z.A (Moves.height z.A (Moves.gridExponent z.A)) (z.tape i) with
  | .padding | .rejected => t = s
  | .ask q =>
    s.pc = z.pc i ∧ Guest.Placed H s.pc (Decode.code s.pc S) ∧
    ∃ out d μ, Decode.Start (z.bank i) (z.src i) out d n s (Spec.svpBits q.query) ∧
      Decode.Run H S (z.bank i) (z.src i) out d n s (Spec.svpBits q.query)
        (T n (Spec.svpBits q.query).length) μ ∧
      ∃ y ∈ μ.support, t = y.state

theorem call_path {i : Fin z.count} {s t : State} (h : z.CallPath H S T i s t) :
    Path H s t (z.interval S T i) := by
  unfold CallPath at h
  unfold interval
  cases e : NetTape.prepare z.A (Moves.height z.A (Moves.gridExponent z.A)) (z.tape i) with
  | padding | rejected =>
    rw [e] at h
    obtain rfl : t = s := h
    exact Path.refl H _
  | ask q =>
    rw [e] at h
    obtain ⟨base, _, out, d, μ, _, r, y, hy, rfl⟩ := h
    rw [← base]
    exact ⟨y.ticks, (r.physical.bounded y hy).trans (ticks_le_price ..),
      r.physical.physical y hy, (r.valid y hy).elapsed⟩

/-- No unpriced transitions between calls. The local host allowances must
cover both sides of each call, also when the plan issues no query. -/
def History (H S : Program) (T : Cost) (states : Fin (z.count+1) → State) : Prop :=
  ∀ i : Fin z.count, ∃ s t pre post, pre + post ≤ z.extra i ∧
    Path H (states i.castSucc) s pre ∧ z.CallPath H S T i s t ∧ Path H t (states i.succ) post

theorem history_path {states : Fin (z.count+1) → State} (h : z.History H S T states) :
    Path H (states 0) (states (Fin.last z.count)) (z.total S T) := by
  apply Path.chain
  intro i
  obtain ⟨s, t, pre, post, cost, before, call, after⟩ := h i
  exact ((before.trans (z.call_path call)).trans after).mono (by omega)

/-- One physical run, with initial storage carried forward. There is no
multiplication of the initial peak by the number of draws. -/
theorem history_resources {states : Fin (z.count+1) → State} (well : WellFormed (states 0))
    (h : z.History H S T states) :
    let s := states 0
    let t := states (Fin.last z.count)
    let total := worstTotal c b S T n L
    ∃ j ≤ total, t ∈ (run H j s).support ∧ t.time ≤ s.time + total ∧
      t.peak ≤ s.peak + 2 * total := by
  intro s t total
  obtain ⟨j, ticks, path, time⟩ := (z.history_path h).mono (z.le_worst S T)
  refine ⟨j, ticks, path, time, ?_⟩
  exact (peak_le_initial_plus_twice_elapsed H j s t well path).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le_iff_le_add'.mpr time)) _)

end Batch

#print axioms Path.chain
#print axioms Batch.call_path
#print axioms Batch.history_resources

end CVPRelease.SvcRate
