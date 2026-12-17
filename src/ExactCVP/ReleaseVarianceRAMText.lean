import ExactCVP.ReleaseVarianceRAMData

/-!
# Fixed program and resource meters

Registers 200–202 hold the d, e and shear array bases. Registers 203–205
hold D and the two words of Q. The program reads k, qs and p in the reverse
sampler's own slots and writes its stride there. The countdown, forward
index, running maximum and total reservation use 210–213.
-/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)


def initOps : Ops :=
  [.const r[211] 0, .const r[212] 0, .add r[210] r[251] r[211]]

def addrOps : Ops :=
  [.add r[24] r[200] r[211], .add r[25] r[201] r[211], .add r[26] r[202] r[211]]

def numOps : Ops :=
  [.load r[20] r[24], .mul r[20] r[204] r[20],
   .mul r[20] r[20] r[203], .mul r[20] r[20] r[203]]

def denOps : Ops :=
  [.load r[23] r[26], .mul r[21] r[205] r[23], .mul r[21] r[21] r[23],
   .load r[23] r[25], .mul r[21] r[21] r[23]]

def raw : Text := .seq (block addrOps) (.seq (block numOps) (block denOps))

/-- The executable bank-indexed version of the library normalizer. -/
def reduceText : Text := .seq raw CenterRAM.normalize

def destOps : Ops :=
  [.add r[24] r[211] r[211], .add r[24] r[252] r[24],
   .const r[25] 1, .add r[25] r[24] r[25], .const r[22] 0]

/-- Both indirect stores are followed by an arithmetic use of the stored word.
Register 23 retains the denominator across the numerator size loop. -/
def putNum : Ops := [.store r[24] r[20], .add r[20] r[20] r[22]]
def putDen : Ops := [.store r[25] r[21], .add r[23] r[21] r[22]]
def save : Text := .seq (block destOps) (.seq (block putNum) (block putDen))

def magnitude : Text := .ifPos r[20] .skip (.atom (.sub r[20] r[22] r[20]))
def raiseMax : Text := .ifPos r[22] (.atom (.add r[212] r[212] r[22])) .skip
def compareText : Text := .seq (.atom (.sub r[22] r[21] r[212])) raiseMax
def countText : Text := .seq Setup.sizeText compareText
def restoreOps : Ops := [.const r[22] 0, .add r[20] r[23] r[22]]
def measure : Text :=
  .seq magnitude (.seq countText (.seq (block restoreOps) countText))

def advanceOps : Ops :=
  [.const r[22] 1, .sub r[210] r[210] r[22], .add r[211] r[211] r[22]]

def body : Text :=
  .seq reduceText (.seq save (.seq measure (block advanceOps)))
def loop : Text := .whilePos r[210] body
def scan : Text := .seq (block initOps) loop

def limitOps : Ops :=
  [.const r[20] 3, .add r[20] r[255] r[20], .mul r[20] r[20] r[20],
   .const r[21] 774840978, .mul r[20] r[21] r[20]]

def strideOps : Ops :=
  [.const r[21] 4, .mul r[21] r[21] r[255], .add r[21] r[212] r[21],
   .const r[22] 42, .add r[21] r[21] r[22], .mul r[254] r[20] r[21],
   .mul r[213] r[251] r[254]]

def reserve : Text := .seq (block limitOps) (block strideOps)
def text : Text := .seq scan reserve

theorem text_clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 110 := rfl

/-- Four signed factors per field. The extra bit covers the unit denominator. -/
def rawWidth (H : ℕ) := 4*H+1
def width (k H p : ℕ) := rawWidth H + 6*p + k + 90
def reduceTicks (H : ℕ) := 12 + (22 + 12*rawWidth H)
def countTicks (B : ℕ) := (1 + (B*7+3)) + 4
def measureTicks (B : ℕ) := 4 + (countTicks B + (2 + countTicks B))
def bodyTicks (H : ℕ) := reduceTicks H + (9 + (measureTicks (rawWidth H) + 3))
def scanTicks (k H : ℕ) := 3 + (k*(bodyTicks H+3)+3)
def ticks (k H : ℕ) := scanTicks k H + 12

theorem ticks_eq (k H : ℕ) : ticks k H = 18 + k*(104*H+97) := by
  unfold ticks scanTicks bodyTicks measureTicks countTicks reduceTicks rawWidth
  ring

theorem width_eq (k H p : ℕ) : width k H p = 4*H + 6*p + k + 91 := by
  unfold width rawWidth
  omega

/-- The caller may retain arbitrary values in all other registers. -/
def countWrites : Finset ℕ := Setup.loopWrites ∪ {212}
def bankWrites : Finset ℕ := temps ∪ {210, 211, 212}
def scanWrites (dst k : ℕ) := bankWrites ∪ rg dst (2*k)
def reserveWrites : Finset ℕ := {20, 21, 22, 213, 254}
def writes (dst k : ℕ) := scanWrites dst k ∪ reserveWrites

theorem mem_bank {j : ℕ} : j ∈ bankWrites ↔
    (20 ≤ j ∧ j < 200) ∨ j = 256 ∨ j = 210 ∨ j = 211 ∨ j = 212 := by
  simp only [bankWrites, Finset.mem_union, mem_temps, Finset.mem_insert, Finset.mem_singleton,
    or_assoc]

theorem mem_writes {j dst k : ℕ} : j ∈ writes dst k ↔
    (20 ≤ j ∧ j < 200) ∨ j = 256 ∨ (210 ≤ j ∧ j ≤ 213) ∨ j = 254 ∨
      (dst ≤ j ∧ j < dst+2*k) := by
  simp only [writes, scanWrites, reserveWrites, Finset.mem_union, mem_bank, mem_rg,
    Finset.mem_insert, Finset.mem_singleton]
  omega

#print axioms text
#print axioms text_clean
#print axioms ticks
#print axioms width
#print axioms writes

end CVPRelease.VarianceRAM
