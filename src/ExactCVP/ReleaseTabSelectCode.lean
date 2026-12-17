import ExactCVP.ReleaseTabSelectLayout

/-! Fixed returning fragments. The count in 22 is saved before the
halving loop uses that cell. Scoring writes 202, so we install the
common denominator in 202 only after the last score store. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)
open RSA.Machine.Primitives

def countOps : Ops :=
  [.const r[23] 1, .mul r[215] r[22] r[23], .mul r[20] r[211] r[23],
   .mul r[211] r[212] r[23], .mul r[214] r[217] r[23]]

def routeOps : Ops :=
  [.mul r[200] r[21] r[23], .mul r[210] r[230] r[23], .mul r[212] r[231] r[23],
   .mul r[213] r[232] r[23], .mul r[216] r[233] r[23], .mul r[217] r[234] r[23],
   .mul r[218] r[235] r[23]]

def marginOps : Ops :=
  [.const r[201] 0, .const r[23] 1, .mul r[202] r[237] r[23], .mul r[204] r[239] r[23],
   .mul r[203] r[236] r[236], .mul r[203] r[203] r[236], .mul r[203] r[203] r[238]]

def prepare : Text :=
  .seq (block countOps) (.seq Setup.sizeText (block routeOps))

def residentText : Text :=
  .seq prepare (.seq ScoreRAM.tableText (.seq (block marginOps) TrimRAM.trimText))

/-- Find the least adequate magnitude width from the raw roots themselves.
This entry needs no payload array and no width argument. -/
def dedupText : Text := .seq DedupPayload.widthText DistinctRows.distinctRows

def selector : Text := .seq dedupText residentText

def residentProgram (pc : ℕ) : Program := fragment ctl (lowered residentText) pc
def program (pc : ℕ) : Program := fragment ctl (lowered selector) pc

def countWrites : Finset ℕ := {23, 215, 20, 211, 214}
def routeWrites : Finset ℕ := {200, 210, 212, 213, 216, 217, 218}
def marginWrites : Finset ℕ := {201, 23, 202, 204, 203}
def prepareWrites := countWrites ∪ (Setup.loopWrites ∪ routeWrites)

def prepareTicks (u : ℕ) := 5 + ((1 + (digits u * 7 + 3)) + 7)

theorem resident_clean : coinFree (lowered residentText) = true := rfl
theorem clean : coinFree (lowered selector) = true := rfl
theorem resident_size : (lowered residentText).size = 156 := rfl
theorem size : (lowered selector).size = 441 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 441 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

#print axioms countOps
#print axioms routeOps
#print axioms marginOps
#print axioms prepare
#print axioms dedupText
#print axioms residentText
#print axioms residentProgram
#print axioms selector
#print axioms program
#print axioms clean
#print axioms size

end CVPRelease.TabSelect
