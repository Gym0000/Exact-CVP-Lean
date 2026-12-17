import ExactCVP.ReleaseGroupEngine
import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseScoreFold
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-!
# Two orientations sharing one saved bank

The stack is addressed from 222, which is initialized from the indirect
link at 257. Its offsets 0 through 3 belong to the score client. Offsets
4 through 16 hold the exact caller words, in register order with 212 last.
-/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Spill (Reg)

def baseReg : Reg := ⟨222, by decide⟩

def caller : List Reg :=
  [⟨120, by decide⟩, ⟨121, by decide⟩, ⟨122, by decide⟩, ⟨123, by decide⟩,
   ⟨124, by decide⟩, ⟨125, by decide⟩, ⟨126, by decide⟩, ⟨127, by decide⟩,
   ⟨128, by decide⟩, ⟨129, by decide⟩, ⟨130, by decide⟩, ⟨131, by decide⟩,
   ⟨212, by decide⟩]

def fields : List Reg := [⟨183, by decide⟩, ⟨184, by decide⟩]

def Caller (i : ℕ) : Prop := (120 ≤ i ∧ i ≤ 131) ∨ i = 212

theorem caller_mem {i : ℕ} : i ∈ Spill.registers caller ↔ Caller i := by
  simp [Spill.registers, caller, Caller]
  omega

theorem caller_valid : Spill.Valid baseReg caller := by
  simp [Spill.Valid, caller, baseReg]

theorem fields_valid : Spill.Valid baseReg fields := by
  simp [Spill.Valid, fields, baseReg]

theorem caller_length : caller.length = 13 := rfl
theorem fields_length : fields.length = 2 := rfl

/-- The first unused address after the two descriptors and the spill. -/
def free (F : ℕ) : ℕ := F + 17

inductive Pass where
  | first
  | second

def offset : Pass → ℕ
  | .first => 0
  | .second => 2

def cursor : Pass → Reg
  | .first => ⟨129, by decide⟩
  | .second => ⟨225, by decide⟩

theorem offset_le (q : Pass) : offset q ≤ 2 := by cases q <;> decide

/-- The old contents of the link are never loaded. -/
def linkOps : Ops :=
  [.const ⟨20, by decide⟩ 257, .store ⟨20, by decide⟩ ⟨129, by decide⟩,
   .load baseReg ⟨20, by decide⟩]

def recoverOps : Ops :=
  [.const ⟨20, by decide⟩ 257, .load baseReg ⟨20, by decide⟩]

def bumpOps : Ops :=
  [.const ⟨20, by decide⟩ 17, .add ⟨129, by decide⟩ baseReg ⟨20, by decide⟩]

/-- Consume the real frontier only after the spill has been reloaded. -/
def forwardOps (q : Pass) : Ops :=
  [.const ⟨20, by decide⟩ 0, .add (cursor q) ⟨173, by decide⟩ ⟨20, by decide⟩]

def startOps : Ops :=
  linkOps ++ (Spill.ops .save baseReg 4 caller ++ bumpOps)

def returnOps (q : Pass) : Ops :=
  recoverOps ++ (Spill.ops .save baseReg (offset q) fields ++
    (Spill.ops .restore baseReg 4 caller ++ forwardOps q))

def startText : Text := block startOps
def betweenText : Text := block (returnOps .first)
def finishText : Text := block (returnOps .second)

def image (os : Ops) : Program := fragment ctl (lowered (block os)) 0
def startCode : Program := image startOps
def betweenCode : Program := image (returnOps .first)
def finishCode : Program := image (returnOps .second)

theorem fixed (os : Ops) (pc : ℕ) : fragment ctl (lowered (block os)) pc = image os :=
  WalkAdvance.block_fixed os pc 0

theorem image_length (os : Ops) : (image os).length = os.length :=
  ScheduleRAM.block_length os 0

theorem text_size (os : Ops) : (lowered (block os)).size = os.length :=
  (fragment_length ctl _ 0).symm.trans (image_length os)

theorem lengths : startCode.length = 44 ∧ betweenCode.length = 49 ∧ finishCode.length = 49 :=
  ⟨rfl, rfl, rfl⟩

theorem deterministic :
    RSA.Machine.Primitives.coinFree (lowered startText) = true ∧
    RSA.Machine.Primitives.coinFree (lowered betweenText) = true ∧
    RSA.Machine.Primitives.coinFree (lowered finishText) = true := ⟨rfl, rfl, rfl⟩

def startWrites (F : ℕ) : Finset ℕ := {20,129,222,257} ∪ rg (F+4) 13

def returnWrites (q : Pass) (F : ℕ) : Finset ℕ :=
  {20,222,(cursor q).val} ∪ Spill.registers caller ∪ rg (F+offset q) 2

theorem mem_start {i F : ℕ} : i ∈ startWrites F ↔
    (i = 20 ∨ i = 129 ∨ i = 222 ∨ i = 257) ∨ (F+4 ≤ i ∧ i < free F) := by
  simp only [startWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
  rfl

theorem mem_return {q : Pass} {i F : ℕ} : i ∈ returnWrites q F ↔
    ((i = 20 ∨ i = 222 ∨ i = (cursor q).val) ∨ Caller i) ∨
      (F+offset q ≤ i ∧ i < F+offset q+2) := by
  simp only [returnWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg,
    caller_mem]

/-- Measured on the thirteen original words alone. -/
noncomputable def savedBits (m : Memory) := Spill.width .save 0 caller m

/-- A returned tag and pointer each fit within the frontier's address width. -/
noncomputable def window (m : Memory) (f : ℕ) : Window :=
  ⟨258, f, savedBits m + addressBits f, by decide⟩

/-- Price in terms of instruction count, maximum caller width and frontier width. -/
def fee (k w a : ℕ) : ℕ := (1 + 3*a + Nat.pow (w+a+a+3) 2) * k

theorem fee_eq (k w a : ℕ) : fee k w a = (1 + 3*a + (w+a+a+3)^2) * k := rfl

theorem unit_fee (m : Memory) (f k : ℕ) :
    (window m f).unit 0 * k = fee k (savedBits m) (addressBits f) := by
  simp only [Window.unit, Window.env, window, Nat.max_zero]
  rfl

#print axioms startOps
#print axioms returnOps
#print axioms image
#print axioms startText
#print axioms betweenText
#print axioms finishText
#print axioms startCode
#print axioms betweenCode
#print axioms finishCode
#print axioms deterministic
#print axioms caller_mem
#print axioms caller_valid
#print axioms fields_valid
#print axioms caller_length
#print axioms fields_length
#print axioms offset_le
#print axioms image_length
#print axioms text_size
#print axioms mem_start
#print axioms mem_return
#print axioms fee
#print axioms fee_eq
#print axioms unit_fee

end CVPRelease.OrderFrame
