import ExactCVP.ReleaseCorrFrame
import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseEdge

/-!
# A single linked correction site

The three immutable arguments in 100–102 are the source base, row count
and output base. The resident header supplies n (19) and cp (24).
Registers 103–107 hold one, rows left, two moving pointers and the result
count. Only 108–112 and compiler control 256 are needed as extra scratch.
-/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program)
open LinftySVP.Algorithm.Structured (fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Set all live batch registers, including the result on empty input. -/
def initOps : Ops :=
  [.const ⟨103, by decide⟩ 1,
   .mul ⟨104, by decide⟩ ⟨101, by decide⟩ ⟨103, by decide⟩,
   .mul ⟨105, by decide⟩ ⟨100, by decide⟩ ⟨103, by decide⟩,
   .mul ⟨106, by decide⟩ ⟨102, by decide⟩ ⟨103, by decide⟩,
   .const ⟨107, by decide⟩ 0]

def initText : Text := block initOps

def startOps : Ops := [.mul ⟨108, by decide⟩ ⟨19, by decide⟩ ⟨103, by decide⟩]

/-- Copy coordinate j after predecrement. The load and store are signed. -/
def wordOps (src dst : Fin 256) : Ops :=
  [.sub ⟨108, by decide⟩ ⟨108, by decide⟩ ⟨103, by decide⟩,
   .add ⟨109, by decide⟩ src ⟨108, by decide⟩,
   .add ⟨110, by decide⟩ dst ⟨108, by decide⟩,
   .load ⟨111, by decide⟩ ⟨109, by decide⟩,
   .store ⟨110, by decide⟩ ⟨111, by decide⟩]

def copyText (src dst : Fin 256) : Text :=
  .seq (block startOps) (.whilePos ⟨108, by decide⟩ (block (wordOps src dst)))

def consumeOps : Ops :=
  [.sub ⟨104, by decide⟩ ⟨104, by decide⟩ ⟨103, by decide⟩,
   .add ⟨105, by decide⟩ ⟨105, by decide⟩ ⟨19, by decide⟩]

def loadText : Text := .seq (copyText ⟨105, by decide⟩ ⟨24, by decide⟩) (block consumeOps)

def testOps : Ops := [.add ⟨112, by decide⟩ ⟨3, by decide⟩ ⟨103, by decide⟩]

def advanceOps : Ops :=
  [.add ⟨106, by decide⟩ ⟨106, by decide⟩ ⟨19, by decide⟩,
   .add ⟨107, by decide⟩ ⟨107, by decide⟩ ⟨103, by decide⟩,
   .const ⟨112, by decide⟩ 0]

def acceptText : Text := .seq (copyText ⟨24, by decide⟩ ⟨106, by decide⟩) (block advanceOps)

/-- Tag -1 gives zero iterations. Tag 0 gives exactly one, including for n = 0. -/
def emitText : Text := .seq (block testOps) (.whilePos ⟨112, by decide⟩ acceptText)

theorem init_size : (lowered initText).size = 5 := rfl
theorem load_size : (lowered loadText).size = 13 := rfl
theorem emit_size : (lowered emitText).size = 20 := rfl

/-- The compiled fragments flank the original resident program, including its spill. -/
def body (e : ℕ) : Program :=
  fragment ctl (lowered loadText) e ++ Correction.caller (e+13) ++
    fragment ctl (lowered emitText) (e+145)

/-- Both unconditional jumps use the preserved positive word at 103. -/
def loop (e : ℕ) : Program :=
  [.jmpPos 104 (e+2), .jmpPos 103 (e+168)] ++ body (e+2) ++ [.jmpPos 103 e]

def program (e : ℕ) : Program := fragment ctl (lowered initText) e ++ loop (e+5)

@[simp] theorem body_length (e : ℕ) : (body e).length = 165 := by
  simp only [body, List.length_append, fragment_length, load_size, emit_size,
    Correction.caller_length]

@[simp] theorem loop_length (e : ℕ) : (loop e).length = 168 := by
  simp [loop]

@[simp] theorem program_length (e : ℕ) : (program e).length = 173 := by
  simp [program, init_size]

def copyTicks (n : ℕ) := 1 + (n * (5 + 3) + 3)
def loadTicks (n : ℕ) := copyTicks n + 2
def emitTicks (n : ℕ) := 1 + (1 * (copyTicks n + 3 + 3) + 3)

/-- Only the destination and these five scratch addresses may be written by a copy. -/
def copySet (q n : ℕ) := (rg 108 4 ∪ {ctl}) ∪ rg q n

theorem mem_copySet {q n a : ℕ} :
    a ∈ copySet q n ↔ ((108 ≤ a ∧ a < 112) ∨ a = 256) ∨ (q ≤ a ∧ a < q+n) := by
  simp only [copySet, Finset.mem_union, mem_rg, Finset.mem_singleton]
  rfl

def initSet := rg 103 5
def loadSet (cp n : ℕ) := copySet cp n ∪ rg 104 2
def emitSet (q len : ℕ) := copySet q len ∪ (rg 106 2 ∪ {112})

theorem mem_loadSet {cp n a : ℕ} :
    a ∈ loadSet cp n ↔ (((108 ≤ a ∧ a < 112) ∨ a = 256) ∨ (cp ≤ a ∧ a < cp+n)) ∨
      (104 ≤ a ∧ a < 106) := by
  simp only [loadSet, Finset.mem_union, mem_copySet, mem_rg]

theorem mem_emitSet {q len a : ℕ} :
    a ∈ emitSet q len ↔ (((108 ≤ a ∧ a < 112) ∨ a = 256) ∨ (q ≤ a ∧ a < q+len)) ∨
      ((106 ≤ a ∧ a < 108) ∨ a = 112) := by
  simp only [emitSet, Finset.mem_union, mem_copySet, mem_rg, Finset.mem_singleton]

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.initText
#print axioms CVPRelease.CorrBatch.loadText
#print axioms CVPRelease.CorrBatch.emitText
#print axioms CVPRelease.Correction.caller
#print axioms CVPRelease.CorrBatch.program
#print axioms CVPRelease.CorrBatch.program_length
