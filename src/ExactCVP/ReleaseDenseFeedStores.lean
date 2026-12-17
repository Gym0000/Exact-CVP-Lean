import ExactCVP.ReleaseDenseFeedPrefix

/-! # Each unused register is physically overwritten -/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (State Program Instr run run_add run_one deterministicState
  step_deterministic constState step_const)
open LinftySVP.Algorithm.Structured (SameOutside)

variable {m n j i : ℕ} {d : Source m n} {o : Side} {P : Program} {s t : State}

theorem zero_suffix (o : Side) :
    (image o).drop 27 = unusedRegs.map (fun r => (.const r.val 0 : Instr)) := by
  cases o <;> rfl

theorem store_index (o : Side) (hi : Unused i) :
    ∃ j, 27 ≤ j ∧ j < 66 ∧ (image o)[j]? = some (.const i 0) := by
  have mem : i ∈ unusedRegs.map Fin.val := List.mem_toFinset.mp (zeroWrites_iff.mpr hi)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  have hit : (.const r.val 0 : Instr) ∈ (image o).drop 27 := by
    rw [zero_suffix]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  obtain ⟨k, eq⟩ := List.mem_iff_getElem?.mp hit
  rw [List.getElem?_drop] at eq
  have lt := (List.getElem?_eq_some_iff.mp eq).choose
  rw [image_length] at lt
  exact ⟨_, by omega, lt, eq⟩

/-- Every prefix has its own exact current PC and live deterministic
state, even when the incoming peak was stale. -/
theorem SetupRun.tick (f : SetupRun d o P s t) (hj : j ≤ 66) :
    ∃ y, run P j s = PMF.pure y ∧ y.pc = s.pc+j ∧ y.halted = false ∧
      y.time ≤ t.time ∧ SameOutside (writes o) s.mem y.mem := by
  have site : Guest.Placed P s.pc (image o) := by rw [← fixed o s.pc]; exact f.path.site
  have trace : ∃ y, run P j s = PMF.pure y ∧ y.pc = s.pc+j := by
    induction j with
    | zero => exact ⟨s, rfl, rfl⟩
    | succ j ih =>
      obtain ⟨y, path, pc⟩ := ih (by omega)
      have seen : y ∈ (run P j s).support := by rw [path, PMF.mem_support_pure_iff]
      have live := (Dock.before_return f.path.run_eq f.path.live (by omega) seen).1
      have fits : j < (image o).length := by rw [image_length]; omega
      let op := (image o)[j]
      have allowed : permitted op = true := List.all_eq_true.mp (approved o) op (List.getElem_mem fits)
      have fetch : P[y.pc]? = some op := by rw [pc, site j fits, List.getElem?_eq_getElem fits]
      have step := step_deterministic P y op live fetch
        (fun e => Bool.false_ne_true (e ▸ allowed : permitted .halt = true))
        (fun a e => Bool.false_ne_true (e ▸ allowed : permitted (.randBit a) = true))
      have dest : (deterministicState y op).pc = y.pc+1 := by
        generalize op = inst at allowed ⊢
        cases inst <;> first | rfl | contradiction
      refine ⟨deterministicState y op, ?_, ?_⟩
      · rw [run_add, path, PMF.pure_bind, run_one, step]
      · rw [dest, pc, Nat.add_assoc]
  obtain ⟨y, path, pc⟩ := trace
  have seen : y ∈ (run P j s).support := by rw [path, PMF.mem_support_pure_iff]
  obtain ⟨live, time⟩ := Dock.before_return f.path.run_eq f.path.live hj seen
  exact ⟨y, path, pc, live, time, f.path.prefix_frame hj seen⟩

/-- Exhibit the fetch and the machine's actual constant-write successor
for every slot. In particular, a slot that was already zero is still written. -/
theorem SetupRun.store (f : SetupRun d o P s t) (hi : Unused i) :
    ∃ j y, 27 ≤ j ∧ j < 66 ∧ run P j s = PMF.pure y ∧
      y.pc = s.pc+j ∧ y.halted = false ∧ P[y.pc]? = some (.const i 0) ∧
      run P (j+1) s = PMF.pure (constState y i 0) ∧ y.mem 190 = s.mem 190 ∧ t.mem i = 0 := by
  obtain ⟨j, lo, lt, inst⟩ := store_index o hi
  obtain ⟨y, path, pc, live, _, frame⟩ := f.tick lt.le
  have site : Guest.Placed P s.pc (image o) := by rw [← fixed o s.pc]; exact f.path.site
  have fetch : P[y.pc]? = some (.const i 0) := by
    rw [pc, site j (by rw [image_length]; exact lt), inst]
  exact ⟨j, y, lo, lt, path, pc, live, fetch, by
    rw [run_add, path, PMF.pure_bind, run_one, step_const P y i 0 live fetch],
    frame _ (anchor_safe o), f.ready.cleared i hi⟩

#print axioms zero_suffix
#print axioms store_index
#print axioms SetupRun.tick
#print axioms SetupRun.store
end CVPRelease.DenseFeed
