import ExactCVP.ReleaseRefinement
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseGramScale

/-!
# The fixed column-cache program

The two countdowns run over words. The matrix countdown decodes a
column-major index by division by the number of rows. Its body is
unreachable when either dimension is zero.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open RSA.Machine.Primitives (coinFree)

/-- Save the selected width in 219. Set the count, source and destination
for the unmodified denominator kernel from the public entry registers. -/
def descriptorOps : Ops :=
  [.const ⟨20, by decide⟩ 1, .mul ⟨219, by decide⟩ ⟨210, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨210, by decide⟩ ⟨204, by decide⟩ ⟨200, by decide⟩,
   .add ⟨210, by decide⟩ ⟨210, by decide⟩ ⟨204, by decide⟩,
   .mul ⟨211, by decide⟩ ⟨208, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨206, by decide⟩ ⟨20, by decide⟩]

/-- Compute the stride product, both target addresses, the column base
and the exclusive frontier. No products or derived pointers are inputs. -/
def pointerOps : Ops :=
  [.mul ⟨213, by decide⟩ ⟨204, by decide⟩ ⟨200, by decide⟩,
   .add ⟨214, by decide⟩ ⟨206, by decide⟩ ⟨213, by decide⟩,
   .add ⟨215, by decide⟩ ⟨214, by decide⟩ ⟨204, by decide⟩,
   .add ⟨216, by decide⟩ ⟨215, by decide⟩ ⟨213, by decide⟩,
   .add ⟨217, by decide⟩ ⟨216, by decide⟩ ⟨204, by decide⟩]

def startOps (r : Fin 256) : Ops := [.const ⟨20, by decide⟩ 1, .mul ⟨21, by decide⟩ r ⟨20, by decide⟩]

/-- k = j*m+i. Read row i, column j, at offset i*n+j. -/
def matrixOps : Ops :=
  [.sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .ediv ⟨23, by decide⟩ ⟨21, by decide⟩ ⟨204, by decide⟩,
   .emod ⟨22, by decide⟩ ⟨21, by decide⟩ ⟨204, by decide⟩,
   .mul ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨200, by decide⟩,
   .add ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨23, by decide⟩,
   .add ⟨22, by decide⟩ ⟨206, by decide⟩ ⟨22, by decide⟩,
   .add ⟨23, by decide⟩ ⟨215, by decide⟩ ⟨21, by decide⟩]

def targetOps : Ops :=
  [.sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .add ⟨22, by decide⟩ ⟨214, by decide⟩ ⟨21, by decide⟩,
   .add ⟨23, by decide⟩ ⟨216, by decide⟩ ⟨21, by decide⟩]

def moveOps : Ops := [.load ⟨22, by decide⟩ ⟨22, by decide⟩,
   .store ⟨23, by decide⟩ ⟨22, by decide⟩]

def gather (r : Fin 256) (index : Ops) : Text :=
  .seq (block (startOps r)) (.whilePos ⟨21, by decide⟩ (.seq (block index) (block moveOps)))

/-- Independent of all matrix data, dimensions, widths and locations. -/
def transposeText : Text :=
  .seq (block pointerOps) (.seq (gather ⟨213, by decide⟩ matrixOps) (gather ⟨204, by decide⟩ targetOps))

def phaseText : Text :=
  .seq (block descriptorOps) (.seq DenomRAM.denomText transposeText)

def transposeCode (pc : ℕ) : Program := fragment ctl (lowered transposeText) pc
def code (pc : ℕ) : Program := fragment ctl (lowered phaseText) pc

theorem transpose_clean : coinFree (lowered transposeText) = true := rfl
theorem phase_clean : coinFree (lowered phaseText) = true := rfl
theorem transpose_size : (lowered transposeText).size = 33 := rfl
theorem phase_size : (lowered phaseText).size = 69 := rfl

theorem code_length (pc : ℕ) : (code pc).length = 69 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, phase_size]

def gatherTicks (d a : ℕ) := 2 + (d * (a + 2 + 3) + 3)
def transposeTicks (m n : ℕ) := 5 + (gatherTicks (n*m) 7 + gatherTicks m 3)
def ticks (m n : ℕ) := 6 + (DenomRAM.ticks (m*n+m) + transposeTicks m n)

theorem transpose_ticks (m n : ℕ) : transposeTicks m n = 12*(m*n) + 8*m + 15 := by
  unfold transposeTicks gatherTicks
  ring

theorem ticks_eq (m n : ℕ) : ticks m n = 34*(m*n) + 30*m + 31 := by
  rw [ticks, DenomRAM.ticks_eq, transpose_ticks]
  omega

def work : Finset ℕ := rg 20 4 ∪ {256}
def gatherWrites (q d : ℕ) : Finset ℕ := work ∪ rg q d
def pointerWrites : Finset ℕ := rg 213 5
def descriptorWrites : Finset ℕ := {20,210,211,212,219}
def transposeWrites (q l : ℕ) : Finset ℕ := pointerWrites ∪ gatherWrites q l
def writes (p l : ℕ) : Finset ℕ :=
  descriptorWrites ∪ (DenomRAM.writes p l ∪ transposeWrites (p+l) l)

variable {a q p d l : ℕ}

theorem mem_work : a ∈ work ↔ (20 ≤ a ∧ a < 24) ∨ a = 256 := by
  rw [work, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_gather : a ∈ gatherWrites q d ↔
    ((20 ≤ a ∧ a < 24) ∨ a = 256) ∨ (q ≤ a ∧ a < q+d) := by
  rw [gatherWrites, Finset.mem_union, mem_work, mem_rg]

theorem mem_transpose : a ∈ transposeWrites q l ↔
    (213 ≤ a ∧ a < 218) ∨ ((20 ≤ a ∧ a < 24) ∨ a = 256) ∨ (q ≤ a ∧ a < q+l) := by
  rw [transposeWrites, Finset.mem_union, pointerWrites, mem_rg, mem_gather]

theorem mem_descriptor : a ∈ descriptorWrites ↔
    a = 20 ∨ (210 ≤ a ∧ a ≤ 212) ∨ a = 219 := by
  simp only [descriptorWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_writes : a ∈ writes p l ↔
    (20 ≤ a ∧ a < 24) ∨ (210 ≤ a ∧ a < 218) ∨ a = 219 ∨ a = 220 ∨ a = 256 ∨
    (p ≤ a ∧ a < p+l+l) := by
  rw [writes, Finset.mem_union, Finset.mem_union, mem_descriptor,
    DenomRAM.mem_writes, mem_transpose]
  omega

#print axioms descriptorOps
#print axioms transposeText
#print axioms phaseText
#print axioms transposeCode
#print axioms code
#print axioms ticks
#print axioms phase_clean
#print axioms ticks_eq
end CVPRelease.ColumnRAM
