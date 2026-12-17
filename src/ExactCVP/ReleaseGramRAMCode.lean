import ExactCVP.ReleaseGramCore
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseOutStream

/-!
# Fixed Gram column programs

Both scans go from the last coordinate down to zero. The counter in 21
is decremented before either load. Register 23 retains the second effective
address for the store, even when the new word is zero.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)

open RSA.Machine.Primitives

def startOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨21, by decide⟩ ⟨210, by decide⟩ ⟨20, by decide⟩]

def dotInit : Ops := startOps ++ [.const ⟨220, by decide⟩ 0]

/-- Register 22 receives the pivot, 24 receives the other coordinate. -/
def fetchOps (b : Fin 256) : Ops :=
  [.sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .add ⟨22, by decide⟩ ⟨211, by decide⟩ ⟨21, by decide⟩,
   .add ⟨23, by decide⟩ b ⟨21, by decide⟩,
   .load ⟨22, by decide⟩ ⟨22, by decide⟩,
   .load ⟨24, by decide⟩ ⟨23, by decide⟩]

def accumOps : Ops :=
  [.mul ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨24, by decide⟩,
   .add ⟨220, by decide⟩ ⟨22, by decide⟩ ⟨220, by decide⟩]

def blendOps : Ops :=
  [.mul ⟨24, by decide⟩ ⟨215, by decide⟩ ⟨24, by decide⟩,
   .mul ⟨22, by decide⟩ ⟨220, by decide⟩ ⟨22, by decide⟩,
   .sub ⟨24, by decide⟩ ⟨24, by decide⟩ ⟨22, by decide⟩,
   .ediv ⟨24, by decide⟩ ⟨24, by decide⟩ ⟨214, by decide⟩,
   .store ⟨23, by decide⟩ ⟨24, by decide⟩]

def dotBody : Text := .seq (block (fetchOps ⟨212, by decide⟩)) (block accumOps)
def blendBody : Text := .seq (block (fetchOps ⟨213, by decide⟩)) (block blendOps)

/-- Only 210, 211, 212 and the two resident columns are read on entry. -/
def dotText : Text := .seq (block dotInit) (.whilePos ⟨21, by decide⟩ dotBody)

/-- Use an already resident multiplier in 220. -/
def blendText : Text := .seq (block startOps) (.whilePos ⟨21, by decide⟩ blendBody)

def projectText : Text := .seq dotText blendText

/-- Copy the dot product to 215 using the constant left by the dot loop. -/
def handoffOps : Ops := [.mul ⟨215, by decide⟩ ⟨220, by decide⟩ ⟨20, by decide⟩]
def diagonalText : Text := .seq dotText (block handoffOps)

/-- Resolve the structured jumps for a live, falling-through fragment. -/
def code (t : Text) (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered t) pc

def dotProgram := code dotText
def projectProgram := code projectText
def diagonalProgram := code diagonalText

theorem dot_size : (lowered dotText).size = 15 := rfl
theorem blend_size : (lowered blendText).size = 17 := rfl
theorem project_size : (lowered projectText).size = 32 := rfl
theorem diagonal_size : (lowered diagonalText).size = 16 := rfl

theorem dot_clean : coinFree (lowered dotText) = true := rfl
theorem blend_clean : coinFree (lowered blendText) = true := rfl
theorem project_clean : coinFree (lowered projectText) = true := rfl
theorem diagonal_clean : coinFree (lowered diagonalText) = true := rfl

theorem code_length (t : Text) (pc : ℕ) : (code t pc).length = (lowered t).size :=
  fragment_length ..

def dotTicks (m : ℕ) := 3 + (m * (7 + 3) + 3)
def blendTicks (m : ℕ) := 2 + (m * (10 + 3) + 3)
def projectTicks (m : ℕ) := dotTicks m + blendTicks m
def diagonalTicks (m : ℕ) := dotTicks m + 1

theorem tick_counts (m : ℕ) :
    dotTicks m = 10*m+6 ∧ blendTicks m = 13*m+5 ∧ projectTicks m = 23*m+11 ∧
      diagonalTicks m = 10*m+7 ∧ projectTicks m ≤ 23*(1+m) := by
  unfold projectTicks diagonalTicks dotTicks blendTicks
  omega

/-- The only temporary cells are 20 through 24 and the control cell 256. -/
def scratch : Finset ℕ := rg 20 5 ∪ {256}
def dotWrites : Finset ℕ := insert 220 scratch
def blendWrites (r m : ℕ) := scratch ∪ rg r m
def projectWrites (r m : ℕ) := dotWrites ∪ rg r m
def diagonalWrites := insert 215 dotWrites

theorem mem_scratch {a : ℕ} :
    a ∈ scratch ↔ (20 ≤ a ∧ a < 25) ∨ a = 256 := Edge.mem_edgeWrites

theorem mem_dotWrites {a : ℕ} :
    a ∈ dotWrites ↔ a = 220 ∨ (20 ≤ a ∧ a < 25) ∨ a = 256 := by
  rw [dotWrites, Finset.mem_insert, mem_scratch]

theorem mem_projectWrites {a r m : ℕ} :
    a ∈ projectWrites r m ↔ (a = 220 ∨ (20 ≤ a ∧ a < 25) ∨ a = 256) ∨
      (r ≤ a ∧ a < r + m) := by
  rw [projectWrites, Finset.mem_union, mem_dotWrites, mem_rg]

theorem scratch_sub : scratch ⊆ dotWrites := Finset.subset_insert ..

theorem blend_sub (r m : ℕ) : blendWrites r m ⊆ projectWrites r m :=
  Finset.union_subset_union scratch_sub (Finset.Subset.refl _)

theorem projectWrites_card {r m : ℕ} (hr : 257 < r) : (projectWrites r m).card = m + 7 := by
  have sep : Disjoint dotWrites (rg r m) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_dotWrites] at ha
    rw [mem_rg] at hb
    omega
  rw [projectWrites, Finset.card_union_of_disjoint sep, show dotWrites.card = 7 by decide]
  simp [rg, Nat.add_comm]

#print axioms dotText
#print axioms fetchOps
#print axioms startOps
#print axioms code
#print axioms dotProgram
#print axioms projectProgram
#print axioms diagonalProgram
#print axioms projectTicks
#print axioms projectWrites_card

end CVPRelease.GramRAM
