import ExactCVP.ReleaseDenseFeedData

/-! # The fixed setup images and physical zero stores -/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (Memory State Program Instr)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open scoped RSA.Machine.Primitives
open ScheduleRAM (Checked code window)
open Transfers (Link)

/-- Save the ten words that will be rearranged. The original target goes
directly to its permanent register, regardless of the orientation. -/
def save : List Link :=
  [(r[22],r[122]), (r[23],r[123]), (r[24],r[124]), (r[25],r[125]),
   (r[26],r[126]), (r[27],r[127]), (r[28],r[128]), (r[29],r[129]),
   (r[30],r[130]), (r[182],r[131]), (r[101],r[121]), (r[102],r[212])]

/-- The allocator starts just beyond the zero row. -/
def advance : Ops := [.add r[104] r[129] r[120]]

/-- Both endpoints of each swap are chosen at image construction time. -/
def install (o : Side) : List Link :=
  [(r[100],o.pick r[24] r[25]), (r[103],o.pick r[26] r[27]),
   (r[122],o.pick r[24] r[25]), (r[123],o.pick r[25] r[24]),
   (r[124],r[23]), (r[125],r[22]), (r[126],r[30]),
   (r[127],o.pick r[182] r[29]), (r[128],o.pick r[29] r[182]),
   (r[129],o.pick r[26] r[27]), (r[130],o.pick r[27] r[26]), (r[131],r[28])]

/-- Register 190 is a hole in the last interval. -/
def unusedRegs : List (Fin 256) :=
  [r[136],r[137],r[138],r[139],r[140],r[141],r[142],r[143],r[144],r[145],
   r[146],r[147],r[148],r[149],r[150],r[151],r[152],r[153],r[154],r[155],
   r[156],r[157],r[158],r[159],r[160],r[161],r[162],r[163],r[164],
   r[189],r[191],r[192],r[193],r[194],r[195],r[196],r[197],r[198],r[199]]

def zeroOps (rs : List (Fin 256)) : Ops := rs.map fun r => .const r 0

def ops (o : Side) : Ops :=
  Transfers.ops save ++ advance ++ Transfers.ops (install o) ++ zeroOps unusedRegs

def setup (o : Side) : Text := block (ops o)
def image (o : Side) := code (setup o) 0

/-- The caller supplies the failure destination. The accepted arm falls
through at pc + 872. There is no branch on orientation in the image. -/
def program (o : Side) (endPC pc : ℕ) : Program :=
  image o ++ GroupEntry.program endPC (pc+66)

def zeroWrites (rs : List (Fin 256)) : Finset ℕ := (rs.map Fin.val).toFinset
def writes (o : Side) : Finset ℕ :=
  Transfers.touched save ∪ {104} ∪ Transfers.touched (install o) ∪ zeroWrites unusedRegs

theorem save_valid : Transfers.valid save := by
  simp [Transfers.valid, save, Transfers.src, Transfers.dest, List.nodup_cons]

theorem install_valid (o : Side) : Transfers.valid (install o) := by
  cases o <;> simp [Transfers.valid, install, Transfers.src, Transfers.dest, Side.pick,
    List.nodup_cons]

theorem zeroWrites_iff {i : ℕ} : i ∈ zeroWrites unusedRegs ↔ Unused i := by
  have eq : unusedRegs.map Fin.val =
      List.range' 136 29 ++ [189] ++ List.range' 191 9 := by decide
  rw [zeroWrites, List.mem_toFinset, eq]
  simp only [List.mem_append, List.mem_singleton, List.mem_range'_1, Unused]
  omega

theorem write_location {o : Side} {i : ℕ} (h : i ∈ writes o) :
    i = 20 ∨ (22 ≤ i ∧ i ≤ 30) ∨ (100 ≤ i ∧ i ≤ 104) ∨
    (122 ≤ i ∧ i ≤ 131) ∨ i = 182 ∨ Unused i := by
  have a : ∀ i ∈ save.map Transfers.dest,
      (22 ≤ i ∧ i ≤ 30) ∨ i = 182 ∨ i = 101 ∨ i = 102 := by decide
  have b : ∀ i ∈ (install o).map Transfers.dest,
      i = 100 ∨ i = 103 ∨ (122 ≤ i ∧ i ≤ 131) := by cases o <;> decide
  simp only [writes, Finset.mem_union, zeroWrites_iff, Finset.mem_singleton,
    Transfers.touched, Finset.mem_insert, Transfers.writes, List.mem_toFinset] at h
  rcases h with (((rfl | ha) | rfl) | (rfl | hb)) | hz
  · exact .inl rfl
  · have := a i ha
    omega
  · omega
  · exact .inl rfl
  · have := b i hb
    omega
  · exact .inr (.inr (.inr (.inr (.inr hz))))

theorem anchor_safe (o : Side) : 190 ∉ writes o := by
  intro h
  have := write_location h
  unfold Unused at this
  omega

theorem high_safe (o : Side) {i : ℕ} (hi : 200 ≤ i) : i ∉ writes o := by
  intro h
  have := write_location h
  unfold Unused at this
  omega

theorem ops_length (o : Side) : (ops o).length = 66 := rfl
theorem size (o : Side) : (lowered (setup o)).size = 66 := by
  rw [← ScheduleRAM.code_length _ 0, setup, ScheduleRAM.block_length, ops_length]
theorem clean (o : Side) : coinFree (lowered (setup o)) = true := by
  cases o <;> decide

theorem fixed (o : Side) (pc : ℕ) : code (setup o) pc = image o :=
  WalkAdvance.block_fixed (ops o) pc 0

theorem image_length (o : Side) : (image o).length = 66 := by
  rw [image, ScheduleRAM.code_length, size]

theorem length (o : Side) (endPC pc : ℕ) : (program o endPC pc).length = 872 := by
  rw [program, List.length_append, image_length, GroupEntry.length]

/-- Check the actual lowered instructions. The setup only adds register
operands and writes literal zero. It never reads the stack anchor. -/
def permitted : Instr → Bool
  | .const i x => decide (i < 200 ∧ i ≠ 190 ∧ x = 0)
  | .add i j k => decide (i < 200 ∧ i ≠ 190 ∧ j < 256 ∧ j ≠ 190 ∧ k < 256 ∧ k ≠ 190)
  | _ => false

theorem approved (o : Side) : (image o).all permitted = true := by
  cases o <;> decide

theorem zero_checked (rs : List (Fin 256)) (w : ℕ) (s : Memory) :
    ∃ z, Checked w (zeroOps rs) s z (zeroWrites rs) ∧
      ∀ i ∈ zeroWrites rs, z i = 0 := by
  induction rs generalizing s with
  | nil => exact ⟨s, ⟨trivial, trivial, rfl⟩, by simp [zeroWrites]⟩
  | cons r rs ih =>
    have first : Checked w [.const r 0] s (s.update r.val 0) (zeroWrites (r::rs)) := by
      constructor
      · have := r.isLt
        simp [safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
          instruction, operands, memoryAddresses, window]
        omega
      · simp [writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, writeAddress, zeroWrites]
      · simp [evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, eval]
    obtain ⟨z, tail, done⟩ := ih (s.update r.val 0)
    have eq : zeroWrites (r::rs) = insert r.val (zeroWrites rs) := by
      simp only [zeroWrites, List.map_cons, List.toFinset_cons]
    refine ⟨z, first.append (tail.enlarge (by rw [eq]; exact Finset.subset_insert ..)), ?_⟩
    intro i hi
    by_cases prior : i ∈ zeroWrites rs
    · exact done i prior
    rw [eq, Finset.mem_insert] at hi
    rw [tail.frame i prior, hi.resolve_right prior]
    simp [Finsupp.update_apply]

#print axioms save
#print axioms advance
#print axioms install
#print axioms unusedRegs
#print axioms ops
#print axioms setup
#print axioms image
#print axioms program
#print axioms approved
#print axioms zero_checked
end CVPRelease.DenseFeed
