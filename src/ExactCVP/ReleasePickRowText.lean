import ExactCVP.ReleasePickRowTotal

/-! Fixed code and frames. The copy runs backwards using the real row width. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- The accepted branch can overwrite 201, so compute the size from 204 again. -/
def predOps : Ops := [.const r[20] 1, .sub r[20] r[204] r[20]]

/-- Reserve every ticket block, including those skipped by an early return. -/
def splitOps : Ops := [.mul r[21] r[212] r[21], .add r[253] r[213] r[21]]

def splitText : Text := .seq (block predOps) (.seq Setup.sizeText (block splitOps))

/-- Registers 20, 21 and 22 receive the width, selected record base and destination. -/
def rowOps : Ops :=
  [.sub r[20] r[248] r[251], .mul r[21] r[215] r[20], .add r[21] r[217] r[21],
   .add r[22] r[250] r[251], .const r[23] 1]

def copyOps : Ops :=
  [.sub r[20] r[20] r[23], .add r[24] r[21] r[20], .load r[25] r[24],
   .add r[24] r[22] r[20], .store r[24] r[25]]

def copyLoop : Text := .whilePos r[20] (block copyOps)
def copyText : Text := .seq (block rowOps) copyLoop
def pickAndCopy : Text := .seq PickTicket.pickText (.seq splitText copyText)
def text : Text := .seq pickAndCopy ReverseRAM.text

theorem prefix_clean : coinFree (lowered pickAndCopy) = true := rfl
theorem text_clean : coinFree (lowered text) = true := rfl
theorem prefix_size : (lowered pickAndCopy).size = 103 := rfl
theorem text_size : (lowered text).size = 486 := rfl

def splitWrites := insert 253 Setup.loopWrites
def copyWrites (dst len : ℕ) := (insert 256 (rg 20 6)) ∪ rg dst len
def writes (vec n k : ℕ) := insert 253 PickTicket.writes ∪ rg (vec+k) (n-k)
def joinedWrites (vec n k : ℕ) := writes vec n k ∪ ReverseRAM.writes vec k

variable {l vec n k dst len : ℕ}

@[simp] theorem mem_split : l ∈ splitWrites ↔ l = 253 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 256 := by
  simp [splitWrites, Setup.loopWrites]

@[simp] theorem mem_copy : l ∈ copyWrites dst len ↔
    l = 256 ∨ 20 ≤ l ∧ l < 26 ∨ dst ≤ l ∧ l < dst+len := by
  simp only [copyWrites, Finset.mem_union, Finset.mem_insert, mem_rg]
  omega

@[simp] theorem mem_writes : l ∈ writes vec n k ↔
    l = 253 ∨ l ∈ PickTicket.writes ∨ vec+k ≤ l ∧ l < vec+k+(n-k) := by
  simp only [writes, Finset.mem_union, Finset.mem_insert, mem_rg, or_assoc]

theorem pick_sub : PickTicket.writes ⊆ writes vec n k :=
  fun _ h => mem_writes.mpr (.inr (.inl h))

theorem split_sub : splitWrites ⊆ writes vec n k := by
  intro l h
  rw [mem_split] at h
  rw [mem_writes, PickTicket.mem_writes]
  omega

theorem copy_sub : copyWrites (vec+k) (n-k) ⊆ writes vec n k := by
  intro l h
  rw [mem_copy] at h
  rw [mem_writes, PickTicket.mem_writes]
  omega

/-- Apart from the one descriptor, every register outside the ticket frame
and every word outside the destination suffix is untouched. -/
theorem kept {m u : Memory} (f : SameOutside (writes vec n k) m u) (high : 256 < l)
    (sep : l < vec+k ∨ vec+n ≤ l) : u l = m l := by
  apply f
  rw [mem_writes, PickTicket.mem_writes]
  omega

theorem joined_kept {m u : Memory} (f : SameOutside (joinedWrites vec n k) m u) (high : 256 < l)
    (hk : k ≤ n) (sep : l < vec ∨ vec+n ≤ l) : u l = m l := by
  apply f
  simp only [joinedWrites, Finset.mem_union, mem_writes, PickTicket.mem_writes,
    ReverseRAM.writes, mem_rg]
  have bank : l ∉ ReverseRAM.bankWrites := fun h => by have := ReverseRAM.bank_bound h; omega
  simp only [bank, false_or]
  omega

def splitTicks (T : ℕ) := 2 + (1 + (7 * Nat.clog 2 T + 3) + 2)
def copyTicks (len : ℕ) := 5 + (8*len+3)

end CVPRelease.PickRow
