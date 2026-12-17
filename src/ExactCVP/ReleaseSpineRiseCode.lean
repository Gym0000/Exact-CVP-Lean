import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseRecPlan
import ExactCVP.ReleaseFlagStage

/-!
# Popping one chronological descriptor

Registers 23, 24 and 25 hold one, six and zero. Register 26 scans the
current record, then (only in the positive arm) the three parent fields.
Each load is immediately consumed. The old values of the output cells and
all temporary registers are immaterial.
-/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)

def popOps : Ops :=
  [.const r[23] 1, .const r[24] 6, .const r[25] 0,
   .sub r[217] r[217] r[24], .sub r[218] r[218] r[23], .add r[26] r[217] r[25]]

def fetchWord (r : Fin 256) : Text :=
  .seq (.atom (.load r r[26]))
    (.seq (.atom (.add r r r[25])) (.atom (.add r[26] r[26] r[23])))

def fetch : List (Fin 256) → Text
  | [] => .skip
  | r :: rs => .seq (fetchWord r) (fetch rs)

def currentRegs : List (Fin 256) := [r[170],r[171],r[172],r[173],r[174],r[175]]
def parentRegs : List (Fin 256) := [r[177],r[178],r[179]]

def current : Text :=
  .seq (block popOps) (.seq (fetch currentRegs) (.atom (.sub r[176] r[205] r[170])))

def seekOps : Ops := [.sub r[26] r[217] r[24], .add r[26] r[26] r[23]]
def sizeOps : Ops := [.add r[20] r[205] r[205], .sub r[20] r[20] r[23]]
def depthOps : Ops :=
  [.const r[20] 24, .mul r[20] r[20] r[21], .mul r[20] r[20] r[179]]
def scaleOps : Ops :=
  [.mul r[177] r[177] r[178], .mul r[178] r[178] r[178],
   .mul r[177] r[177] r[21], .const r[179] 1]

/-- The index is consumed before its temporary cell becomes the mode bit. -/
def scale : Text := .seq (block sizeOps) (.seq Setup.sizeText
  (.seq (block depthOps) (.seq Setup.powText (block scaleOps))))

def parent : Text := .seq (block seekOps) (.seq (fetch parentRegs) scale)
def original : Text := block [.const r[177] 0, .const r[178] 0, .const r[179] 0]

/-- The guard is the count *after* removing the current row. -/
def opt : Text := .ifPos r[218] parent original
def text : Text := .seq current opt
def loop : Text := .whilePos r[218] text

def program (pc : ℕ) : Program := fragment ctl (lowered text) pc
def loopProgram (pc : ℕ) : Program := fragment ctl (lowered loop) pc

theorem current_size : (lowered current).size = 25 := rfl
theorem parent_size : (lowered parent).size = 39 := rfl
theorem text_size : (lowered text).size = 70 := rfl
theorem loop_size : (lowered loop).size = 75 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 70 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem loop_length (pc : ℕ) : (loopProgram pc).length = 75 := by
  rw [loopProgram, LinftySVP.Algorithm.Structured.fragment_length, loop_size]

theorem clean : coinFree (lowered text) = true ∧ coinFree (lowered loop) = true := ⟨rfl,rfl⟩
theorem checked : VarianceRAM.checked (CenterRAM.image text) = true := rfl
theorem loop_checked : VarianceRAM.checked (CenterRAM.image loop) = true := rfl

theorem sites {P : Program} {pc : ℕ} (h : At P pc (program pc)) :
    P[pc+25]? = some (.jmpPos 218 (pc+31)) ∧
    At P (pc+26) (fragment ctl (lowered original) (pc+26)) ∧
    At P (pc+31) (fragment ctl (lowered parent) (pc+31)) := by
  have site : At P (pc+25) (fragment ctl (lowered opt) (pc+25)) := h.second
  obtain ⟨test, no, _, yes⟩ := Returning.if_parts site
  exact ⟨test,no,yes⟩

theorem loop_site {P : Program} {pc : ℕ} (h : At P pc (loopProgram pc)) :
    At P (pc+3) (program (pc+3)) := h.whileParts.2.2.1

def writes : Finset ℕ := rg 20 7 ∪ rg 170 10 ∪ {217,218,256}

theorem mem_writes {r : ℕ} : r ∈ writes ↔
    20 ≤ r ∧ r ≤ 26 ∨ 170 ≤ r ∧ r ≤ 179 ∨ r = 217 ∨ r = 218 ∨ r = 256 := by
  simp only [writes, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem preserved {u v : Memory} (fr : SameOutside writes u v) (r : ℕ)
    (keep : 257 ≤ r ∨ 140 ≤ r ∧ r ≤ 169 ∨ r = 205) : v r = u r :=
  fr _ (by rw [mem_writes]; omega)

theorem writes_card : writes.card = 20 := by decide

/-- Exponent counted by the doubling loop, using the original rank. -/
def depth (n i : ℕ) := 24 * Regime.logarithm n * i

theorem depth_eq (n i : ℕ) : depth n i = CVP.Parameters.ell n * (24*i) := by
  rw [depth, Regime.logarithm_eq]
  ring

theorem power_eq (n i : ℕ) : power n i = 2 ^ depth n i := by
  change Pick.N n ^ (24*i) = _
  rw [Pick.N_eq, ← pow_mul, depth_eq]

def target (p : Fraction) (n i : ℕ) : Fraction :=
  ⟨p.num * p.den * power n i, p.den * p.den⟩

theorem target_spec {p : Fraction} {s : ℚ} (pos : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (n i : ℕ) : PickScan.Represents (target p n i) (Pick.qSq s n i) ∧
      0 < (target p n i).num := by
  obtain ⟨pair, num⟩ := WindowStep.positivePair_spec pos val
  have hp : 0 < (power n i : ℤ) := Int.natCast_pos.mpr (pow_pos (Pick.N_pos n) _)
  have good := mul_pos num hp
  refine ⟨⟨good.le, pair.den, ?_⟩, good⟩
  change (((WindowStep.positivePair p).num * (power n i : ℤ) : ℤ) : ℚ) /
    (WindowStep.positivePair p).den = _
  rw [Int.cast_mul, Int.cast_natCast, mul_div_right_comm, pair.exactValue,
    Pick.qSq, Pick.rescale_eq pos.le _ _ (by decide), Nat.cast_one, div_one]
  rfl

def scaleTicks (n i : ℕ) := 2 + ((1+(Regime.logarithm n*7+3)) +
  (3 + ((1+(depth n i*6+3)) + 4)))
def parentTicks (n i : ℕ) := 2 + (9 + scaleTicks n i)

theorem parent_count (n i : ℕ) :
    parentTicks n i = 28 + 7*(2*n-1).size + 6*depth n i := by
  unfold parentTicks scaleTicks Regime.logarithm
  rw [ScalarBounds.bits_eq_size]
  omega

#print axioms program
#print axioms loopProgram
#print axioms target
#print axioms parentTicks
#print axioms target_spec
#print axioms sites
#print axioms checked

end CVPRelease.SpineRise
