import ExactCVP.ReleaseRiseFrameAccess

/-! # Input widths and caller protection at the return boundary -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}
variable {slot : Slot} {n r budget : ℕ}
open CVPRelease.Flow (Exit Segment)

variable {p : PMF (List (Coeff k))} {μ : PMF (Exit (List (Coeff k)))}
open Spine (Frame)
open PickScan (Fraction)
open SpineRAM (top)
variable {N d l old : ℕ} {q : Fraction} {fs : List (Frame N)} {hj : j < fs.length}
  {ch : List (Coeff l)}

variable {M : Metadata} {hi : i+1 < fs.length}

/-- A final-state allowance. A worker may temporarily touch more of
the caller's store. This set is deliberately used only at return. -/
def changes (F G : ℕ) := (rg 0 257 \ Spill.registers fields) ∪ rg F (G-F)

theorem Restored.equal (h : Restored m v) (mem : j ∈ Spill.registers fields) :
    v j = m j := by
  simp [Spill.registers,fields] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.height
  · exact h.rank
  · exact h.packed
  · exact h.denom
  · exact h.split
  · exact h.cap
  · exact h.original
  · exact h.cursor
  · exact h.left

theorem Output.caller (out : Output F G R m xs v) (clean : Guest.Clean F m) :
    SameOutside (changes F G) m v := by
  intro j hj
  rw [changes,Finset.mem_union,Finset.mem_sdiff,mem_rg,mem_rg] at hj
  have := out.grows
  by_cases lo : j < 257
  · exact out.toRestored.equal (by by_contra miss; exact hj (.inl ⟨⟨by omega,lo⟩,miss⟩))
  by_cases old : j < F
  · exact out.saved.prior j (by omega) old
  have tail : G ≤ j := by omega
  exact (out.next.clean j tail).trans (clean j (by omega)).symm

/-- All nine widths are visible at the ascent interface. The temporary,
the old link and the consumed descriptor ports have no width obligation. -/
def metadataWidth (M : Metadata) (N d j : ℕ) :=
  max (max (max (addressBits M.m) (addressBits M.n)) (max (addressBits M.packed) (bits M.D)))
    (max (max (addressBits M.d) (addressBits M.a))
      (max (addressBits N) (max (addressBits (top d j)) (addressBits j))))

theorem Ascending.width (h : Ascending M d F old q fs i hi ch m) :
    savedWidth m = metadataWidth M N d (i+1) := by
  have entry := h.original
  have cur := h.current.ready
  have iff (r : ℕ) : savedWidth m ≤ r ↔ metadataWidth M N d (i+1) ≤ r := by
    have parts : savedWidth m ≤ r ↔
        bits (m 160) ≤ r ∧ bits (m 161) ≤ r ∧ bits (m 162) ≤ r ∧ bits (m 163) ≤ r ∧
        bits (m 165) ≤ r ∧ bits (m 166) ≤ r ∧ bits (m 205) ≤ r ∧ bits (m 217) ≤ r ∧
        bits (m 218) ≤ r := by
      rw [savedWidth_le]
      constructor
      · intro le
        exact ⟨le 160 (by decide),le 161 (by decide),le 162 (by decide),le 163 (by decide),
          le 165 (by decide),le 166 (by decide),le 205 (by decide),le 217 (by decide),le 218 (by decide)⟩
      · intro all j mem
        have cases : j = 160 ∨ j = 161 ∨ j = 162 ∨ j = 163 ∨ j = 165 ∨ j = 166 ∨
            j = 205 ∨ j = 217 ∨ j = 218 := by omega
        rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rw [parts,entry.ambient,entry.cols,entry.columns,entry.denom,entry.split,entry.cap,
      cur.rank,cur.ptr,cur.count]
    simp only [Address.cast_bits,metadataWidth,max_le_iff,and_assoc]
  exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)

/-- A bound in terms of public fields, actual row count, frontier and
elapsed worker time, with no supplied save or reload price. -/
theorem Ascending.price (h : Ascending M d F old q fs i hi ch s.mem)
    (br : Branch H slot F n s x y z xs) (sel : Selected F G R xs y.mem) :
    z.time ≤ s.time + (y.time-x.time) + 1141 + 38 * addressBits F +
        18 * metadataWidth M N d (i+1) + 2 * addressBits G + addressBits xs.length := by
  have bound := spillCost_le h.entry.high h.width.le
  have le : addressBits R ≤ addressBits G := Nat.size_le_size ((Nat.le_add_right ..).trans sel.room)
  rw [br.clock,sel.charge]
  unfold spillBound at bound
  omega

open GaussRAM (relocate)

/-- An exhaustive definition keeps the executable linker axiom-free. -/
def shift (pc : ℕ) : LinftySVP.Algorithm.Instr → LinftySVP.Algorithm.Instr
  | .const d x => .const d x
  | .add d a b => .add d a b
  | .sub d a b => .sub d a b
  | .mul d a b => .mul d a b
  | .ediv d a b => .ediv d a b
  | .emod d a b => .emod d a b
  | .load d a => .load d a
  | .store a b => .store a b
  | .jmpPos a target => .jmpPos a (pc+target)
  | .randBit d => .randBit d
  | .halt => .halt

/-- Direct linking from a primitive supplied at address zero. -/
def primitive (origin : Program) (pc : ℕ) : Program := origin.map (shift pc)

theorem primitive_eq (origin : Program) (pc : ℕ) :
    primitive origin pc = origin.map (relocate pc) := by
  have eq : shift pc = relocate pc := by funext op; cases op <;> rfl
  rw [primitive,eq]

theorem primitive_relocate (origin : Program) (pc : ℕ) :
    program (primitive origin) pc = (program (primitive origin) 0).map (relocate pc) := by
  apply program_relocate
  intro p
  rw [primitive_eq,primitive_eq,List.map_map]
  congr 1
  funext op
  cases op <;> simp [relocate]

theorem text_relocate (worker : Text) (pc : ℕ) :
    program (ScheduleRAM.code worker) pc =
      (program (ScheduleRAM.code worker) 0).map (relocate pc) := by
  rw [← wrap_image,← wrap_image]
  exact GaussRAM.fragment_shift pc _ 0

#print axioms Output.caller
#print axioms Ascending.width
#print axioms Ascending.price
#print axioms primitive
#print axioms primitive_eq
#print axioms primitive_relocate
#print axioms text_relocate

end CVPRelease.RiseFrame
