import ExactCVP.ReleaseRouteTapeTrace

/-!
# Fixed backwards decoder

The list entry reads registers 200 through 206 in the order source, mark
length B, group width p, depth k, count u, path output, mark output.
All seven survive the call. The single-record entry takes its exclusive
end in 20 and uses 201 through 203. It returns the mark start in 20
and the packed route in 21.

22 counts down group bits, 23 holds the current group tag, 24 saves the
side, 25 counts digits and 26 holds one. The outer loop uses 27 for the
remaining records and 28, 29 for its two advancing output pointers.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)

/-- A pointer always starts one past the next cell to be read. -/
def bitOps : Ops :=
  [.sub r[20] r[20] r[26], .load r[23] r[20], .sub r[23] r[23] r[26],
   .add r[21] r[21] r[21], .add r[21] r[21] r[23], .sub r[22] r[22] r[26]]

def groupText : Text := .whilePos r[22] (block bitOps)

def sideOps : Ops :=
  [.sub r[20] r[20] r[26], .load r[24] r[20], .sub r[24] r[24] r[26],
   .mul r[22] r[202] r[26]]

def finishOps : Ops :=
  [.add r[21] r[21] r[21], .add r[21] r[21] r[24], .sub r[25] r[25] r[26]]

def digitText : Text := .seq (block sideOps) (.seq groupText (block finishOps))

def digitsText : Text := .whilePos r[25] digitText

def seedOps : Ops := [.const r[26] 1, .const r[21] 0, .add r[25] r[203] r[26]]
def skipOps : Ops := [.sub r[20] r[20] r[201]]

/-- A complete single-record call. The final subtraction jumps over all marks. -/
def recordText : Text := .seq (block seedOps) (.seq digitsText (block skipOps))

def setupOps : Ops :=
  [.const r[26] 1, .add r[20] r[202] r[26], .add r[25] r[203] r[26],
   .mul r[20] r[25] r[20], .add r[20] r[201] r[20], .mul r[20] r[20] r[204],
   .add r[20] r[200] r[20], .mul r[27] r[204] r[26],
   .mul r[28] r[205] r[26], .mul r[29] r[206] r[26]]

def emitOps : Ops :=
  [.store r[28] r[21], .store r[29] r[20], .add r[28] r[28] r[26],
   .add r[29] r[29] r[26], .sub r[27] r[27] r[26]]

def bodyText : Text := .seq recordText (block emitOps)
def loopText : Text := .whilePos r[27] bodyText

/-- The code contains no addresses or dimensions supplied by the caller. -/
def listText : Text := .seq (block setupOps) loopText

def recordProgram (pc : ℕ) := TapeRAM.image recordText pc
def listProgram (pc : ℕ) := TapeRAM.image listText pc

theorem record_size : (lowered recordText).size = 27 := rfl
theorem list_size : (lowered listText).size = 47 := rfl
theorem record_clean : coinFree (lowered recordText) = true := rfl
theorem list_clean : coinFree (lowered listText) = true := rfl

def groupTicks (p : ℕ) := 9*p + 3
def digitTicks (p : ℕ) := 4 + (groupTicks p + 3)
def digitsTicks (p n : ℕ) := n * (digitTicks p + 3) + 3
def recordTicks (p k : ℕ) := 3 + (digitsTicks p (k+1) + 1)
def loopTicks (p k u : ℕ) := u * (recordTicks p k + 5 + 3) + 3
def listTicks (p k u : ℕ) := 10 + loopTicks p k u

theorem record_rate (p k : ℕ) :
    recordTicks p k = 7 + (k+1)*(9*p+13) ∧
    recordTicks p k ≤ 20*(p+1)*(k+1) := by
  unfold recordTicks digitsTicks digitTicks groupTicks
  constructor
  · ring
  · nlinarith [Nat.zero_le (p*k)]

theorem list_rate (p k u : ℕ) :
    listTicks p k u = 13 + u * (15 + (k+1)*(9*p+13)) ∧
    listTicks p k u ≤ 28*(u+1)*(p+1)*(k+1) := by
  rw [listTicks, loopTicks, (record_rate p k).1]
  constructor
  · ring
  · nlinarith [Nat.zero_le (p*k), Nat.zero_le (u*k), Nat.zero_le (u*p), Nat.zero_le (u*p*k)]

def groupWrites := insert 256 (rg 20 4)
def digitWrites := insert 256 (rg 20 6)
def recordWrites := insert 256 (rg 20 7)
def work := insert 256 (rg 20 10)
def outputs (d e u : ℕ) := rg d u ∪ rg e u
def listWrites (d e u : ℕ) := work ∪ outputs d e u

/-- These addresses are relative to the original mark start. -/
def routeCells (q B p k : ℕ) := rg (q+B) ((k+1)*(p+1))

/-- High source cells of the whole list, with the marks left out. -/
def listCells (q B p k : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | u+1 => routeCells (q + recordBits B p k * u) B p k ∪ listCells q B p k u

theorem group_sub : groupWrites ⊆ digitWrites :=
  Finset.insert_subset_insert 256 (rg_mono (by decide))
theorem digit_sub : digitWrites ⊆ recordWrites :=
  Finset.insert_subset_insert 256 (rg_mono (by decide))
theorem record_sub : recordWrites ⊆ work :=
  Finset.insert_subset_insert 256 (rg_mono (by decide))

#print axioms recordText
#print axioms listText
#print axioms recordProgram
#print axioms listProgram
#print axioms list_rate

end CVPRelease.RouteTape
