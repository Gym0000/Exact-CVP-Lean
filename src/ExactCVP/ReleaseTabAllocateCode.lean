import ExactCVP.ReleaseTabAllocateLayout

/-! Direct register arithmetic followed by the unmodified selector. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open RSA.Machine.Primitives

/-- Copy the live raw descriptor and build the three length-u arrays. -/
def rawOps : Ops :=
  [.const r[23] 1, .mul r[210] r[118] r[23], .mul r[211] r[117] r[23],
   .mul r[212] r[141] r[23], .mul r[214] r[113] r[23],
   .add r[215] r[214] r[117], .add r[216] r[215] r[117], .add r[217] r[216] r[117]]

/-- Compute the row capacity once. Cell 213 will be reinitialized by
the selector's scan. The selector does not write the new frontier. -/
def spaceOps : Ops :=
  [.mul r[213] r[117] r[141], .mul r[233] r[214] r[23], .mul r[234] r[215] r[23],
   .add r[235] r[217] r[213], .add r[113] r[235] r[213]]

/-- The original rank and signed scalar words pass through unchanged. -/
def dataOps : Ops :=
  [.mul r[230] r[140] r[23], .mul r[231] r[142] r[23], .mul r[232] r[143] r[23],
   .mul r[236] r[144] r[23], .mul r[237] r[145] r[23], .mul r[238] r[146] r[23],
   .mul r[239] r[147] r[23]]

def prepare : Text := .seq (block rawOps) (.seq (block spaceOps) (block dataOps))
def caller : Text := .seq prepare TabSelect.selector
def program (pc : ℕ) : Program := fragment ctl (lowered caller) pc

def rawWrites : Finset ℕ := {23, 210, 211, 212, 214, 215, 216, 217}
def spaceWrites : Finset ℕ := {213, 233, 234, 235, 113}
def dataWrites : Finset ℕ := {230, 231, 232, 236, 237, 238, 239}
def prepWrites := rawWrites ∪ (spaceWrites ∪ dataWrites)

theorem mem_prepWrites {i : ℕ} :
    i ∈ prepWrites ↔ i = 23 ∨ i = 113 ∨ 210 ≤ i ∧ i ≤ 217 ∨ 230 ≤ i ∧ i ≤ 239 := by
  simp only [prepWrites, rawWrites, spaceWrites, dataWrites, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem prepare_clean : coinFree (lowered prepare) = true := rfl
theorem clean : coinFree (lowered caller) = true := coinFree_seq prepare_clean TabSelect.clean
theorem prepare_size : (lowered prepare).size = 20 := rfl
theorem size : (lowered caller).size = 461 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 461 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

theorem sites {P : Program} {pc : ℕ} (h : At P pc (program pc)) :
    At P pc (fragment ctl (lowered prepare) pc) ∧
    At P (pc+20) (TabSelect.program (pc+20)) :=
  ⟨h.first, h.second⟩

theorem program_at (front back : Program) :
    At (front ++ (program front.length ++ back)) front.length (program front.length) := by
  simpa only [Nat.zero_add] using
    (At.self (front ++ (program front.length ++ back))).right.left

#print axioms rawOps
#print axioms spaceOps
#print axioms dataOps
#print axioms prepare
#print axioms caller
#print axioms program
#print axioms clean
#print axioms size
#print axioms sites

end CVPRelease.TabAllocate
