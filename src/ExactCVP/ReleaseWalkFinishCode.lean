import ExactCVP.ReleaseWalkState
import ExactCVP.ReleaseVerifyBlock

/-!
# Returning text for a stopped walk cursor

The caller dispatches to the first instruction here. Both phases use the
same verifier. A final test of its status word protects all three outputs
from stale or rejected coordinates.
-/

namespace CVPRelease.WalkFinish

open WalkState CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Convert the stopped phase and optional best to the verifier convention.
The signed subtraction leaves -1 in 245 on abort, when the flag is zero. -/
def prepareOps : Ops :=
  [.const r[20] 1, .sub r[246] r[255] r[20], .sub r[245] r[249] r[20]]

/-- No output word occurs as an arithmetic operand here. -/
def zeroOps : Ops := [.const r[251] 0, .const r[252] 0, .const r[253] 0]

def sanitize : Text := .ifPos r[250] .skip (block zeroOps)

def text : Text := .seq (block prepareOps) (.seq VerifyBlock.text sanitize)

/-- Place the complete returning fragment at the absolute entry address. -/
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

def length : ℕ := 41

theorem clean : coinFree (lowered text) = true := rfl

theorem text_size : (lowered text).size = length := rfl

theorem code_length (pc : ℕ) : (code pc).length = length := by
  rw [code, fragment_length, text_size]

/-- The verifier returns to the final status test at offset 35. The two
jumps of the sanitizer have the same destination, the caller's next PC. -/
theorem code_eq (pc : ℕ) : code pc =
    [.const 20 1, .sub 246 255 20, .sub 245 249 20] ++
    (VerifyBlock.code (pc+3) ++
      [.jmpPos 250 (pc+41), .const 251 0, .const 252 0, .const 253 0,
       .const 256 1, .jmpPos 256 (pc+41)]) := rfl

theorem placed_code (before after : Program) :
    At (before ++ code before.length ++ after) before.length (code before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The only extra writes beyond the verifier's scratch are the two
cursor words repurposed for the optional candidate. -/
def writeList : List ℕ := [20,21,22,23,24,25,245,246,250,251,252,253,256]

def writes : Finset ℕ := ⟨writeList, (by decide : writeList.Nodup)⟩

theorem mem_writes {i : ℕ} :
    i ∈ writes ↔ (20 ≤ i ∧ i < 26) ∨ i = 245 ∨ i = 246 ∨ (250 ≤ i ∧ i < 254) ∨ i = 256 := by
  simp [writes, writeList]
  omega

theorem verifier_subset : VerifyBlock.writes ⊆ writes := by
  intro i hi
  rw [VerifyBlock.mem_writes] at hi
  rw [mem_writes]
  omega

theorem writes_subset :
    writes ⊆ Finset.Icc 20 59 ∪ {245,246} ∪ Finset.Icc 250 253 ∪ {256} := by
  intro i
  simp only [mem_writes, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  omega

variable {N P base dst h r : ℕ} {x : Block N} {m u : Memory}

theorem keep_fixed (fixed : Fixed m N P base dst h r) (fr : SameOutside writes m u) :
    Fixed u N P base dst h r := by
  have keep (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 215) : u i = m i :=
    fr i (by rw [mem_writes]; omega)
  exact ⟨(keep _ (by decide) (by decide)).trans fixed.dim,
    (keep _ (by decide) (by decide)).trans fixed.side,
    (keep _ (by decide) (by decide)).trans fixed.source,
    (keep _ (by decide) (by decide)).trans fixed.fields,
    (keep _ (by decide) (by decide)).trans fixed.denom,
    (keep _ (by decide) (by decide)).trans fixed.multiplier⟩

theorem keep_encoded (high : 256 < base) (enc : BlockABI.Encoded m base x)
    (fr : SameOutside writes m u) : BlockABI.Encoded u base x := by
  have keep (i : ℕ) (hi : base ≤ i) : u i = m i := fr i (by rw [mem_writes]; omega)
  exact ⟨fun i j => (keep _ (by omega)).trans (enc.1 i j),
    fun i j => (keep _ (by omega)).trans (enc.2.1 i j),
    fun i j => (keep _ (by omega)).trans (enc.2.2 i j)⟩

def sanitizeTicks : Option (Coord N) → ℕ
  | none => 6
  | some _ => 1

/-- Counts include the control transfers emitted by the returning compiler. -/
def ticks (candidate : Option ℕ) (out : Option (Coord N)) : ℕ :=
  3 + (VerifyBlock.ticks candidate + sanitizeTicks out)

theorem ticks_le (candidate : Option ℕ) (out : Option (Coord N)) :
    ticks candidate out ≤ 38 := by
  have := VerifyBlock.ticks_le candidate
  cases out <;> simp only [ticks, sanitizeTicks] <;> omega

/-- The exclusive address ceiling covers three squares of side P. The
window bounds the width of data operands, independently of other memory. -/
def window (h base P : ℕ) : Window := VerifyBlock.window base P (h+3)

theorem room (fit : N ≤ P) (h base : ℕ) : VerifyBlock.Room (window h base P) base N := by
  have full := VerifyBlock.room_window base P (h+3)
  have small := Nat.mul_le_mul fit fit
  exact ⟨full.ctrl, le_trans (by omega) full.tables⟩

#print axioms prepareOps
#print axioms zeroOps
#print axioms sanitize
#print axioms text
#print axioms code
#print axioms length
#print axioms clean
#print axioms code_length
#print axioms code_eq
#print axioms placed_code
#print axioms writeList
#print axioms writes
#print axioms mem_writes
#print axioms verifier_subset
#print axioms writes_subset
#print axioms keep_fixed
#print axioms keep_encoded
#print axioms sanitizeTicks
#print axioms ticks
#print axioms ticks_le
#print axioms window
#print axioms room

end CVPRelease.WalkFinish
