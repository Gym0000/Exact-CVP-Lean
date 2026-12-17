import ExactCVP.ReleaseSpineBudgetTables

/-!
# Prefix transport without independent resampling

Every supported prefix extends to a supported whole history. Conversely,
dropping the newer tables of any whole history gives a supported prefix.
The next conditional emission uses precisely the head of this suffix.
-/

namespace CVPRelease.SpineBudget

open Spine (Frame)
open SpineLaw (Agreement edges rank confidence joint finalTable History Table
  top terminal erase read kernel recorded)
open ForestCost (total rows indexCap)
open RecPlan (fair)
open RationalChart (projectOff)
open ForestArgs (emitArgs)

variable {p n b d i : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {back : List (Frame n)} {f g : Frame n} {h : History} {ys : Table}

theorem prefix_iff (hi : i < back.length) :
    h ∈ (joint fair A t b (back.take (i+1))).support ↔
      ∃ full ∈ (joint fair A t b back).support, full.drop (back.length-(i+1)) = h := by
  rw [← SpineLaw.prefix_joint A t b hi, PMF.mem_support_map_iff]

theorem prefix_step (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ) (hi : i+1 < back.length) :
    joint fair A t b (back.take (i+2)) =
      (joint fair A t b (back.take (i+1))).bind fun old =>
        (kernel fair A t b back[i+1] back[i] (top old)).map (fun y => y :: old) :=
  SpineLaw.sweep_take _ _ hi

/-- This iff includes both directions of the conditional support statement.
In particular any supported result on the shared child can be continued. -/
theorem prefix_step_iff (hi : i+1 < back.length) :
    ys :: h ∈ (joint fair A t b (back.take (i+2))).support ↔
      h ∈ (joint fair A t b (back.take (i+1))).support ∧
      ys ∈ (kernel fair A t b back[i+1] back[i] (top h)).support := by
  rw [prefix_step A t b hi, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨old,ho,mem⟩
    obtain ⟨z,hz,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact ⟨ho,hz⟩
  · exact fun ⟨ho,hz⟩ => ⟨h,ho,(PMF.mem_support_map_iff ..).mpr ⟨ys,hz,rfl⟩⟩

theorem edge_at (hi : i+1 < back.length) : (back[i+1],back[i]) ∈ edges back :=
  List.mem_of_getElem? (SpineLaw.edge_get back i hi)

theorem frame_at (hi : i < back.length) : back[i] ∈ back.reverse :=
  List.mem_reverse.mpr (List.getElem_mem _)

theorem total_drop_le {α : Type*} (v : α → ℕ) (s : List α) (i : ℕ) :
    total v (s.drop i) ≤ total v s := by
  have h := total_append v (s.take i) (s.drop i)
  rw [List.take_append_drop] at h
  exact (Nat.le_add_left ..).trans_eq h.symm

theorem child_at (law : Agreement A t q b back) (hi : i < back.length)
    (mem : h ∈ (joint fair A t b (back.take (i+1))).support) :
    Child A t b back[i] (top h) := by
  obtain ⟨full,hf,rfl⟩ := (prefix_iff hi).mp mem
  have a := child law (SpineLaw.split_at hi) hf
  rw [List.length_reverse, List.length_drop] at a
  exact a

/-- A state storing just the live table can use the same bound. -/
theorem live_at (law : Agreement A t q b back) (hi : i < back.length)
    (mem : ys ∈ (finalTable fair A t b (back.take (i+1))).support) :
    Child A t b back[i] ys := by
  rw [← SpineLaw.top_joint] at mem
  obtain ⟨_,hm,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  exact child_at law hi hm

theorem prefix_bounds (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true) (hi : i < back.length)
    (mem : h ∈ (joint fair A t (confidence n) (back.take (i+1))).support) :
    let g := back[i]
    h.length = i+1 ∧ Child A t (confidence n) g (top h) ∧
    g.remaining ≤ residual n d ∧ (top h).length ≤ rowLimit n d ∧
    (top h).length.size ≤ indexCap n (confidence n) (residual n d) ∧
    (top h).flatten.length ≤ rowLimit n d * residual n d ∧
    scans h ≤ recordLimit n d + 1 ∧ words h ≤ (recordLimit n d + 1) * n := by
  intro g
  have cert := child_at law hi mem
  have le := (outgoing law (frame_at hi)).trans (filter_cut ok).2.2
  have len := cert.length.trans (ForestCost.rows_mono _ _ le)
  refine ⟨?_,cert,le,len,cert.counter.trans (ForestCost.indexCap_mono _ _ le),
    cert.payload.trans_le (Nat.mul_le_mul len le),?_⟩
  · obtain ⟨full,hf,rfl⟩ := (prefix_iff hi).mp mem
    rw [List.length_drop, (law.shape hf).1]
    omega
  · obtain ⟨full,hf,rfl⟩ := (prefix_iff hi).mp mem
    have hfull := history law ok hf
    exact ⟨(total_drop_le ..).trans hfull.rows,
      (total_drop_le ..).trans (hfull.payload.trans (Nat.mul_le_mul_right _ hfull.rows))⟩

/-- One kernel handoff at an actual cursor. The typed child, the
controller continuation and the size of any supported destination all
refer to this same outcome. No header hypothesis is needed for payment. -/
theorem next (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true) (hi : i+1 < back.length)
    (mem : h ∈ (joint fair A t (confidence n) (back.take (i+1))).support) (addr : ℕ) :
    let f := back[i+1]
    let g := back[i]
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let x := emitArgs n g.cols g.result.index addr
    let childRows := read (localRank A g) (top h)
    let draw := recorded fair A t (confidence n) f g (top h)
    Emission n d f g x ∧ Child A t (confidence n) g (top h) ∧
    draw = RecPlan.emit fair B y g.variance (SpineLaw.goalSq f) n (confidence n) childRows ∧
    (∀ m, ForestArgs.Live x m →
      draw = ForestArgs.emitFrom fair m B y g.variance (SpineLaw.goalSq f) n childRows) ∧
    ∀ z ∈ (kernel fair A t (confidence n) f g (top h)).support,
      z :: h ∈ (joint fair A t (confidence n) (back.take (i+2))).support ∧
      Child A t (confidence n) f z ∧ z.length ≤ x.slots ∧
      addr + z.flatten.length ≤ x.frontier ∧
      ∃ full ∈ (joint fair A t (confidence n) back).support,
        full.drop (back.length-(i+2)) = z :: h := by
  intro f g B y x childRows draw
  have cg := law.trace.context _ (frame_at (Nat.lt_of_succ_lt hi))
  have call := emission law ok (edge_at hi) addr
  refine ⟨call,child_at law (Nat.lt_of_succ_lt hi) mem,
    SpineLaw.recorded_eq fair cg t _ f _,fun _ init => SpineLaw.header_eq fair cg init t f _,?_⟩
  intro z hz
  have move := (prefix_step_iff hi).mpr ⟨mem,hz⟩
  have len := (kernel_rows hz).trans_eq call.slots.symm
  have payload := (flatten_length (SpineLaw.kernel_width hz)).trans_le
    (Nat.mul_le_mul_right _ len)
  exact ⟨move,child_at law hi move,len,Nat.add_le_add_left payload addr,(prefix_iff hi).mp move⟩

end CVPRelease.SpineBudget
