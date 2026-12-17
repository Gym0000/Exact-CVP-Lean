import ExactCVP.ReleaseSpillSandwich

/-! # The 26-word main-loop register bank -/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

def mainReg (i : Fin 26) : Reg := ⟨230 + i.val, Nat.add_lt_add_left i.isLt 230⟩

def mainRegs : List Reg := List.ofFn mainReg

def mainSave : Text := saveText mainRegs
def mainRestore : Text := restoreText mainRegs
def mainSaveCode : Program := saveCode mainRegs
def mainRestoreCode : Program := restoreCode mainRegs

theorem main_length : mainRegs.length = 26 := List.length_ofFn

theorem main_index (i : ℕ) (hi : i < 26) :
    mainRegs[i]'(main_length.symm ▸ hi) = mainReg ⟨i, hi⟩ := by
  simp only [mainRegs, List.getElem_ofFn]

theorem main_valid : Valid mainPtr mainRegs := by
  constructor
  · apply List.nodup_ofFn_ofInjective
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq : 230+i.val = 230+j.val))
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    simp only [mainReg, mainPtr]
    omega

theorem main_registers {j : ℕ} : j ∈ registers mainRegs ↔ 230 ≤ j ∧ j ≤ 255 := by
  rw [mem_registers]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    simp only [mainReg]
    omega
  · rintro ⟨lo, hi⟩
    let i : Fin 26 := ⟨j-230, by omega⟩
    exact ⟨mainReg i, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp only [mainReg, i]; omega⟩

theorem main_images : mainSaveCode.length = 78 ∧ mainRestoreCode.length = 78 ∧
    (lowered mainSave).size = 78 ∧ (lowered mainRestore).size = 78 := by
  simp only [mainSaveCode, mainRestoreCode, mainSave, mainRestore, saveCode, restoreCode,
    saveText, restoreText, image_length, text_size, main_length]
  decide

/-- Descriptor and incumbent words, including the pointer itself. -/
def Protected (m u : Memory) : Prop := ∀ j, 100 ≤ j → j ≤ 119 → u j = m j

variable {d : Direction} {H : Program} {s t a b z : State} {p w j n : ℕ} {m u : Memory}

theorem main_protected (high : 258 ≤ p)
    (fr : SameOutside (writes d mainPtr p mainRegs) m u) : Protected m u := by
  intro k lo hi
  apply fr
  have tmp : (scratch mainPtr).val = 20 := rfl
  cases d with
  | save => rw [mem_save]; omega
  | restore => simp only [writes, Finset.mem_insert, main_registers]; omega

theorem Return.main_prefix (q : Return H d mainPtr p mainRegs w s t)
    (hj : j ≤ 78) (seen : z ∈ (run H j s).support) : Protected s.mem z.mem :=
  main_protected q.high (q.prefix_frame (by rw [main_length]; exact hj) seen)

theorem Return.main_end (q : Return H d mainPtr p mainRegs w s t) :
    run H 78 s = PMF.pure t ∧ t.pc = s.pc + 78 ∧ t.halted = false ∧
      t.mem 104 = (p : ℤ) ∧ Protected s.mem t.mem := by
  have eq := q.run_eq
  have pc := q.next
  rw [main_length] at eq pc
  exact ⟨eq, pc, q.live, q.pointer, main_protected q.high q.frame⟩

theorem main_save_placed (high : 258 ≤ p) (ptr : s.mem 104 = (p : ℤ))
    (live : s.halted = false) (pl : Guest.Placed H s.pc mainSaveCode) :
    ∃ t, Return H .save mainPtr p mainRegs (width .save p mainRegs s.mem) s t ∧
      (∀ i < 26, t.mem (p+i) = s.mem (230+i)) ∧ Protected s.mem t.mem := by
  obtain ⟨t, q⟩ := save_placed main_valid high ptr live pl
  refine ⟨t, q, ?_, main_protected q.high q.frame⟩
  intro i hi
  have eq := q.saved i (main_length.symm ▸ hi)
  rw [main_index i hi] at eq
  exact eq

theorem main_restore_placed (high : 258 ≤ p) (ptr : s.mem 104 = (p : ℤ))
    (live : s.halted = false) (pl : Guest.Placed H s.pc mainRestoreCode) :
    ∃ t, Return H .restore mainPtr p mainRegs (width .restore p mainRegs s.mem) s t ∧
      (∀ i < 26, t.mem (230+i) = s.mem (p+i)) ∧ Protected s.mem t.mem := by
  obtain ⟨t, q⟩ := restore_placed main_valid high ptr live pl
  refine ⟨t, q, ?_, main_protected q.high q.frame⟩
  intro i hi
  have eq := q.reloaded i (main_length.symm ▸ hi)
  rw [main_index i hi] at eq
  exact eq

/-- The entire register bank is recovered even if the middle changed
each register. The descriptors at the middle exit survive the reload. -/
theorem main_sandwich (q : Return H .save mainPtr p mainRegs w s a)
    (mid : b ∈ (run H n a).support) (kept : Kept p 26 a.mem b.mem)
    (ptr : b.mem 104 = (p : ℤ)) (live : b.halted = false)
    (pl : Guest.Placed H b.pc mainRestoreCode) :
    ∃ t, Sandwich H mainPtr mainPtr p mainRegs w n s a b t ∧
      t ∈ (run H (78+n+78) s).support ∧
      (∀ j, 230 ≤ j → j ≤ 255 → t.mem j = s.mem j) ∧
      Protected s.mem a.mem ∧ Protected b.mem t.mem ∧
      t.time ≤ s.time + (b.time-a.time) + 2 * costBound 26 w (addressBits (p+26)) := by
  obtain ⟨t, x⟩ := q.around main_valid mid (by rw [main_length]; exact kept) ptr live pl
  have reached := x.supported
  have paid := x.paid
  rw [main_length, show 3*26 = 78 from rfl] at reached
  rw [main_length] at paid
  refine ⟨t, x, reached, ?_, main_protected q.high q.frame,
    main_protected q.high x.restore.frame, paid⟩
  intro j lo hi
  obtain ⟨r, hr, rfl⟩ := mem_registers.mp (main_registers.mpr ⟨lo, hi⟩)
  exact x.recovered hr

#print axioms mainReg
#print axioms mainRegs
#print axioms mainSave
#print axioms mainRestore
#print axioms mainSaveCode
#print axioms mainRestoreCode
#print axioms main_images
#print axioms main_save_placed
#print axioms main_restore_placed
#print axioms Return.main_prefix
#print axioms Return.main_end
#print axioms main_sandwich

end CVPRelease.Spill
