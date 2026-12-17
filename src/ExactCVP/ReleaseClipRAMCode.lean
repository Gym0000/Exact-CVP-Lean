import ExactCVP.ReleaseClipRAMArithmetic

/-!
# Fixed clipping text

210–214 use the scalar scoring convention. The zero target is writable.
217 and 218 supply the integer scale and the exponent. On return 220
holds the raw score, 221 the squared threshold and 222 their difference.
-/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open RSA.Machine.Primitives (coinFree)

def zeroInit (len dest : Fin 256) : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨21, by decide⟩ len ⟨20, by decide⟩,
   .mul ⟨22, by decide⟩ dest ⟨20, by decide⟩,
   .const ⟨23, by decide⟩ 0]

def zeroStep : Ops :=
  [.sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .add ⟨24, by decide⟩ ⟨22, by decide⟩ ⟨21, by decide⟩,
   .store ⟨24, by decide⟩ ⟨23, by decide⟩]

/-- Fill backwards, including a real store at offset zero when nonempty. -/
def zeroText (len dest : Fin 256) : Text :=
  .seq (block (zeroInit len dest)) (.whilePos ⟨21, by decide⟩ (block zeroStep))

def targetText := zeroText ⟨210, by decide⟩ ⟨213, by decide⟩
def rejectText := zeroText ⟨211, by decide⟩ ⟨214, by decide⟩

def powerInit : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨21, by decide⟩ ⟨218, by decide⟩ ⟨20, by decide⟩,
   .const ⟨221, by decide⟩ 1]

def doubleOps : Ops :=
  [.sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .add ⟨221, by decide⟩ ⟨221, by decide⟩ ⟨221, by decide⟩]

def squareOps : Ops :=
  [.mul ⟨221, by decide⟩ ⟨217, by decide⟩ ⟨221, by decide⟩,
   .mul ⟨221, by decide⟩ ⟨221, by decide⟩ ⟨221, by decide⟩]

def powerText : Text :=
  .seq (block powerInit) (.whilePos ⟨21, by decide⟩ (block doubleOps))

def thresholdText : Text := .seq powerText (block squareOps)

def setupText : Text := .seq targetText thresholdText

def compareOps : Ops := [.sub ⟨222, by decide⟩ ⟨220, by decide⟩ ⟨221, by decide⟩]

def branchText : Text := .ifPos ⟨222, by decide⟩ rejectText .skip

/-- The suffix can reuse the same initialized target and threshold. -/
def applyText : Text := .seq ScoreRAM.scoreText (.seq (block compareOps) branchText)

def clipText : Text := .seq setupText applyText

def clipProgram (pc : ℕ) : Program := fragment ctl (lowered clipText) pc

theorem clip_clean : coinFree (lowered clipText) = true := rfl
theorem clip_size : (lowered clipText).size = 73 := rfl
theorem clip_length (pc : ℕ) : (clipProgram pc).length = 73 := by
  rw [clipProgram, LinftySVP.Algorithm.Structured.fragment_length, clip_size]

def zeroTicks (l : ℕ) := 4 + (l * (3+3) + 3)
def powerTicks (u : ℕ) := 3 + (u * (2+3) + 3)
def setupTicks (m u : ℕ) := zeroTicks m + (powerTicks u + 2)
def branchTicks (n : ℕ) (keep : Bool) := if keep then 3 else 1 + zeroTicks n
def applyTicks (m n : ℕ) (keep : Bool) :=
  ScoreRAM.scoreTicks m n + (1 + branchTicks n keep)
def ticks (m n u : ℕ) (keep : Bool) := setupTicks m u + applyTicks m n keep
def budget (m n u : ℕ) := m*(10*n+23) + 5*u + 6*n + 32

theorem ticks_eq (m n u : ℕ) (keep : Bool) :
    ticks m n u keep = m*(10*n+23) + 5*u + 27 + (if keep then 0 else 6*n+5) := by
  unfold ticks setupTicks applyTicks branchTicks zeroTicks powerTicks
  rw [(ScoreRAM.score_rate m n).1]
  cases keep <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem ticks_le (m n u : ℕ) (keep : Bool) : ticks m n u keep ≤ budget m n u := by
  rw [ticks_eq, budget]
  split <;> omega

/-- Each phase has its own frame, so that a caller can reuse the setup. -/
def zeroWrites (d l : ℕ) := Edge.edgeWrites ∪ rg d l
def powerWrites : Finset ℕ := {20,21,221,256}
def setupWrites (q m : ℕ) := zeroWrites q m ∪ powerWrites
def applyWrites (r n : ℕ) := insert 222 (ScoreRAM.scoreWrites ∪ rg r n)
def writes (q r m n : ℕ) := setupWrites q m ∪ applyWrites r n

variable {a q r m n : ℕ}

theorem mem_zero : a ∈ zeroWrites q m ↔
    ((20 ≤ a ∧ a < 25) ∨ a = 256) ∨ q ≤ a ∧ a < q+m := by
  rw [zeroWrites, Finset.mem_union, Edge.mem_edgeWrites, mem_rg]

theorem mem_setup : a ∈ setupWrites q m ↔
    (20 ≤ a ∧ a < 25) ∨ a = 256 ∨ a = 221 ∨ q ≤ a ∧ a < q+m := by
  simp only [setupWrites, Finset.mem_union, mem_zero, powerWrites,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_apply : a ∈ applyWrites r n ↔
    (20 ≤ a ∧ a < 30) ∨ a = 202 ∨ a = 220 ∨ a = 222 ∨ a = 256 ∨ r ≤ a ∧ a < r+n := by
  rw [applyWrites, Finset.mem_insert, Finset.mem_union, ScoreRAM.mem_scoreWrites, mem_rg]
  omega

theorem mem_writes : a ∈ writes q r m n ↔
    (20 ≤ a ∧ a < 30) ∨ a = 202 ∨ (220 ≤ a ∧ a ≤ 222) ∨ a = 256 ∨
    (q ≤ a ∧ a < q+m) ∨ (r ≤ a ∧ a < r+n) := by
  rw [writes, Finset.mem_union, mem_setup, mem_apply]
  omega

#print axioms zeroText
#print axioms targetText
#print axioms rejectText
#print axioms powerText
#print axioms thresholdText
#print axioms setupText
#print axioms applyText
#print axioms clipText
#print axioms clipProgram
#print axioms ticks_le
#print axioms clip_clean
#print axioms clip_size
#print axioms clip_length
#print axioms ticks_eq
#print axioms mem_zero
#print axioms mem_setup
#print axioms mem_apply
#print axioms mem_writes

end CVPRelease.ClipRAM
