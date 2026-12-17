import ExactCVP.ReleaseScheduleRAM
import ExactCVP.ReleaseEdge

/-!
# Fixed spill images

Each slot uses a literal offset, an addition and one indirect transfer.
The list, direction and pointer register are compile-time parameters. The
base address and the signed words come from the executing memory.
-/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)

abbrev Reg := Fin 256

/-- The pointer register used by the main-loop instance and by default. -/
def mainPtr : Reg := ⟨104, by decide⟩

inductive Direction where
  | save
  | restore

/-- Pick a single temporary distinct from the pointer, even for pointer 20. -/
def scratch (h : Reg) : Reg := if h.val = 20 then ⟨21, by decide⟩ else ⟨20, by decide⟩

def Valid (h : Reg) (rs : List Reg) : Prop :=
  rs.Nodup ∧ ∀ r ∈ rs, r.val ≠ h.val ∧ (r.val < 20 ∨ 22 < r.val)

theorem scratch_range (h : Reg) : (scratch h).val = 20 ∨ (scratch h).val = 21 := by
  unfold scratch
  split <;> simp

theorem ptr_ne (h : Reg) : h.val ≠ (scratch h).val := by
  unfold scratch
  split <;> simp_all

variable {h r : Reg} {rs : List Reg}

theorem Valid.tail (ok : Valid h (r :: rs)) : Valid h rs :=
  ⟨(List.nodup_cons.mp ok.1).2, fun _ hr => ok.2 _ (List.mem_cons_of_mem _ hr)⟩

theorem Valid.ne (ok : Valid h rs) (hr : r ∈ rs) : r.val ≠ (scratch h).val := by
  have := (ok.2 r hr).2
  have := scratch_range h
  omega

/-- The sole memory transfer of one slot. -/
def transfer (d : Direction) (tmp r : Reg) : Named.Op Reg :=
  match d with
  | .save => .store tmp r
  | .restore => .load r tmp

def piece (d : Direction) (h r : Reg) (k : ℕ) : Ops :=
  [.const (scratch h) (k : ℤ), .add (scratch h) h (scratch h), transfer d (scratch h) r]

/-- Emit consecutive offsets starting at k. No runtime loop or branch is needed. -/
def ops (d : Direction) (h : Reg) (k : ℕ) : List Reg → Ops
  | [] => []
  | r :: rs => piece d h r k ++ ops d h (k+1) rs

def text (d : Direction) (h : Reg) (rs : List Reg) : Text := block (ops d h 0 rs)

def image (d : Direction) (h : Reg) (rs : List Reg) : Program :=
  fragment ctl (lowered (text d h rs)) 0

def saveText (rs : List Reg) (h : Reg := mainPtr) : Text := text .save h rs
def restoreText (rs : List Reg) (h : Reg := mainPtr) : Text := text .restore h rs
def saveCode (rs : List Reg) (h : Reg := mainPtr) : Program := image .save h rs
def restoreCode (rs : List Reg) (h : Reg := mainPtr) : Program := image .restore h rs

theorem ops_length (d : Direction) (h : Reg) (k : ℕ) (rs : List Reg) :
    (ops d h k rs).length = 3 * rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    rw [ops, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    rfl

theorem fixed (d : Direction) (h : Reg) (rs : List Reg) (pc : ℕ) :
    fragment ctl (lowered (text d h rs)) pc = image d h rs :=
  WalkAdvance.block_fixed _ pc 0

theorem image_length (d : Direction) (h : Reg) (rs : List Reg) :
    (image d h rs).length = 3 * rs.length :=
  (ScheduleRAM.block_length (ops d h 0 rs) 0).trans (ops_length ..)

theorem text_size (d : Direction) (h : Reg) (rs : List Reg) :
    (lowered (text d h rs)).size = 3 * rs.length :=
  (fragment_length ctl (lowered (text d h rs)) 0).symm.trans (image_length ..)

theorem deterministic (d : Direction) (h : Reg) (rs : List Reg) :
    coinFree (lowered (text d h rs)) = true := by
  suffices ∀ k, coinFree (lowered (block (ops d h k rs))) = true from this 0
  induction rs with
  | nil => intro k; rfl
  | cons r rs ih =>
    intro k
    cases d <;> exact ih (k+1)

/-- Both direct names and effective addresses are physical natural indices. -/
def src (d : Direction) (r : Reg) (a : ℕ) : ℕ :=
  match d with
  | .save => r.val
  | .restore => a

def dst (d : Direction) (r : Reg) (a : ℕ) : ℕ :=
  match d with
  | .save => a
  | .restore => r.val

def registers (rs : List Reg) : Finset ℕ := (rs.map Fin.val).toFinset

def writes (d : Direction) (h : Reg) (p : ℕ) (rs : List Reg) : Finset ℕ :=
  insert (scratch h).val (match d with
    | .save => rg p rs.length
    | .restore => registers rs)

theorem mem_registers {j : ℕ} : j ∈ registers rs ↔ ∃ r ∈ rs, r.val = j := by
  simp [registers]

theorem mem_save {j p : ℕ} : j ∈ writes .save h p rs ↔
    j = (scratch h).val ∨ p ≤ j ∧ j < p + rs.length := by
  simp [writes]

theorem mem_restore {j p : ℕ} : j ∈ writes .restore h p rs ↔
    j = (scratch h).val ∨ ∃ r ∈ rs, r.val = j := by
  simp [writes, mem_registers]

theorem writes_cons (d : Direction) (h r : Reg) (p : ℕ) (rs : List Reg) :
    writes d h p (r :: rs) = insert (dst d r p) (writes d h (p+1) rs) := by
  cases d with
  | save =>
    ext j
    simp only [mem_save, Finset.mem_insert, List.length_cons, dst]
    omega
  | restore =>
    simp [writes, registers, dst, Finset.insert_comm]

/-- The order refers to entry words, including for a nonmonotone register list. -/
def Ordered (d : Direction) (p : ℕ) (rs : List Reg) (m u : Memory) : Prop :=
  ∀ i (hi : i < rs.length), u (dst d rs[i] (p+i)) = m (src d rs[i] (p+i))

/-- Only words actually transferred need to fit the data part of the window. -/
def Fits (d : Direction) (p : ℕ) (rs : List Reg) (m : Memory) (w : ℕ) : Prop :=
  ∀ i (hi : i < rs.length), bits (m (src d rs[i] (p+i))) ≤ w

/-- The maximum source width is zero for an empty list. -/
noncomputable def width (d : Direction) (p : ℕ) (rs : List Reg) (m : Memory) : ℕ :=
  Finset.univ.sup (fun i : Fin rs.length => bits (m (src d rs[i.val] (p+i.val))))

theorem fits_width (d : Direction) (p : ℕ) (rs : List Reg) (m : Memory) :
    Fits d p rs m (width d p rs m) := by
  intro i hi
  exact Finset.le_sup (f := fun j : Fin rs.length => bits (m (src d rs[j.val] (p+j.val))))
    (Finset.mem_univ ⟨i, hi⟩)

theorem width_le_iff {d : Direction} {p w : ℕ} {m : Memory} :
    width d p rs m ≤ w ↔ Fits d p rs m w := by
  constructor
  · exact fun le i hi => (fits_width d p rs m i hi).trans le
  · intro fits
    exact Finset.sup_le fun i _ => fits i.val i.isLt

#print axioms mainPtr
#print axioms scratch
#print axioms transfer
#print axioms piece
#print axioms text
#print axioms image
#print axioms ops
#print axioms saveText
#print axioms restoreText
#print axioms saveCode
#print axioms restoreCode
#print axioms image_length
#print axioms deterministic
#print axioms width_le_iff

end CVPRelease.Spill
