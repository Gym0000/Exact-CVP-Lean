import ExactCVP.ReleaseParityKeysBinary

/-!
# Returning texts for parity packing and representative selection

Register 202 holds the stride n and 217 points to the signed coefficient
table. The other arguments follow the WinnerRAM convention. Register 210
holds u, and 211 through 216 point to keys, scores, stamps, winners,
minimum scores and output. Each table is zero-based. The two counted loops
fill the keys backwards. WinnerRAM then scans forwards in source ID order.
-/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)

def digitOps : Ops :=
  [.sub r[21] r[21] r[20],
   .add r[23] r[27] r[21],
   .load r[23] r[23],
   .const r[24] 2,
   .emod r[23] r[23] r[24],
   .add r[22] r[22] r[22],
   .add r[22] r[22] r[23]]

/-- The scalar call takes n in 202 and the row address in 27, returning in 22. -/
def rowText : Text :=
  .seq (block Edge.zeroOps) (.whilePos r[21] (block digitOps))

def initOps : Ops := [.const r[25] 1, .mul r[26] r[210] r[25]]

def addressOps : Ops :=
  [.sub r[26] r[26] r[25],
   .mul r[27] r[26] r[202],
   .add r[27] r[217] r[27]]

def storeOps : Ops := [.add r[29] r[211] r[26], .store r[29] r[22]]

def packBody : Text := .seq (block addressOps) (.seq rowText (block storeOps))

/-- Exactly one high store per row, including for zero stride. -/
def packText : Text := .seq (block initOps) (.whilePos r[26] packBody)

/-- Selection uses the resident scores and the keys written by the first fragment. -/
def text : Text := .seq packText WinnerRAM.winnerRAM

def packProgram (pc : ℕ) : LinftySVP.Algorithm.Program := LinftySVP.Algorithm.Structured.fragment ctl (lowered packText) pc
def program (pc : ℕ) : LinftySVP.Algorithm.Program := LinftySVP.Algorithm.Structured.fragment ctl (lowered text) pc

theorem pack_clean : coinFree (lowered packText) = true := rfl
theorem clean : coinFree (lowered text) = true := rfl
theorem row_size : (lowered rowText).size = 15 := rfl
theorem pack_size : (lowered packText).size = 27 := rfl
theorem size : (lowered text).size = 109 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 109 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

def rowTicks (n : ℕ) := 3 + (n*(7+3)+3)
def bodyTicks (n : ℕ) := 3 + (rowTicks n + 2)
def packTicks (u n : ℕ) := 2 + (u*(bodyTicks n+3)+3)
def ticks (u n : ℕ) := packTicks u n + WinnerRAM.ticks u

theorem pack_rate (u n : ℕ) : packTicks u n = u*(10*n+14)+5 := by
  unfold packTicks bodyTicks rowTicks
  ring

theorem rate (u n : ℕ) : ticks u n = u*(10*n+83)+24 := by
  rw [ticks, pack_rate, WinnerRAM.ticks]
  ring

theorem ticks_le (u n : ℕ) : ticks u n ≤ (u+1)*(10*n+83) := by
  rw [rate, Nat.succ_mul u]
  omega

/-- Every scratch word may be dirty. Register 256 is the compiler control word. -/
def packWrites (out u : ℕ) := Edge.controlWrites ∪ rg out u

theorem mem_packWrites {a out u : ℕ} :
    a ∈ packWrites out u ↔ ((20 ≤ a ∧ a < 30) ∨ a = 256) ∨ out ≤ a ∧ a < out + u := by
  rw [packWrites, Finset.mem_union, Edge.mem_controlWrites, mem_rg]

theorem cell_sub (out : ℕ) {u : ℕ} (i : Fin u) :
    Edge.cellWrites (out+i.val) ⊆ packWrites out u := by
  apply Finset.insert_subset
  · exact Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
  · exact Finset.subset_union_left

variable {n u p out : ℕ}

/-- Tick-by-tick indirect accesses. The log is a specification only. -/
def digitLog (p : ℕ) (x : Spec.Coeff n) (j : Fin n) : Log :=
  [none, none, some (.read (p+j.val) (x j)), none, none, none, none]

def rowLog (p : ℕ) (x : Spec.Coeff n) : Log :=
  [none, none, none] ++ loopLog (digitLog p x) n le_rfl

def bodyLog (p out : ℕ) (xs : List (Spec.Coeff n)) (i : Fin xs.length) : Log :=
  [none, none, none] ++ (rowLog (p+i.val*n) (xs.get i) ++
    [none, some (.write (out+i.val) (key (xs.get i)))])

def packLog (p out : ℕ) (xs : List (Spec.Coeff n)) : Log :=
  [none, none] ++ loopLog (bodyLog p out xs) xs.length le_rfl

theorem rowLog_length (p : ℕ) (x : Spec.Coeff n) : (rowLog p x).length = rowTicks n := by
  rw [rowLog, List.length_append, loopLog_length (ticks := 7) (fun _ => rfl)]
  rfl

theorem bodyLog_length (p out : ℕ) (xs : List (Spec.Coeff n)) (i : Fin xs.length) :
    (bodyLog p out xs i).length = bodyTicks n := by
  rw [bodyLog, List.length_append, List.length_append, rowLog_length]
  rfl

theorem packLog_length (p out : ℕ) (xs : List (Spec.Coeff n)) :
    (packLog p out xs).length = packTicks xs.length n := by
  rw [packLog, List.length_append, loopLog_length (bodyLog_length p out xs)]
  rfl

#print axioms pack_clean
#print axioms clean
#print axioms row_size
#print axioms pack_size
#print axioms size
#print axioms rowTicks
#print axioms bodyTicks
#print axioms packTicks
#print axioms pack_rate
#print axioms ticks_le
#print axioms mem_packWrites
#print axioms cell_sub
#print axioms rowLog_length
#print axioms bodyLog_length
#print axioms packLog_length
#print axioms digitOps
#print axioms rowText
#print axioms initOps
#print axioms addressOps
#print axioms storeOps
#print axioms packBody
#print axioms packText
#print axioms packProgram
#print axioms text
#print axioms program
#print axioms ticks
#print axioms program_length
#print axioms rate

end CVPRelease.ParityKeys
