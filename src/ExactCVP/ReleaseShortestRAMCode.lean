import ExactCVP.ReleaseShortestRAMMetric

/-! One returning fragment with runtime dimensions. The register containing k
is separate from the count produced for the table scorer. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open RSA.Machine.Primitives (coinFree)

/-- Set up the forward identity writer and compute n+k in the table ABI. -/
def setupOps : Ops :=
  [.const ⟨120, by decide⟩ 1,
   .mul ⟨121, by decide⟩ ⟨211, by decide⟩ ⟨211, by decide⟩,
   .const ⟨122, by decide⟩ 0,
   .add ⟨123, by decide⟩ ⟨211, by decide⟩ ⟨120, by decide⟩,
   .add ⟨215, by decide⟩ ⟨211, by decide⟩ ⟨126, by decide⟩]

/-- At flat position t the diagonal indicator is 1 div (1 + t mod (n+1)).
Both divisors are positive. Every cell is stored exactly once. -/
def unitOps : Ops :=
  [.emod ⟨124, by decide⟩ ⟨122, by decide⟩ ⟨123, by decide⟩,
   .add ⟨124, by decide⟩ ⟨124, by decide⟩ ⟨120, by decide⟩,
   .ediv ⟨124, by decide⟩ ⟨120, by decide⟩ ⟨124, by decide⟩,
   .add ⟨125, by decide⟩ ⟨214, by decide⟩ ⟨122, by decide⟩,
   .add ⟨122, by decide⟩ ⟨122, by decide⟩ ⟨120, by decide⟩,
   .sub ⟨121, by decide⟩ ⟨121, by decide⟩ ⟨120, by decide⟩,
   .store ⟨125, by decide⟩ ⟨124, by decide⟩]

def unitsText : Text := .seq (block setupOps) (.whilePos ⟨121, by decide⟩ (block unitOps))

/-- The nonpositive branch refreshes the constant and jumps over the comparison.
Both outcomes of this gate cost four instructions. -/
def refresh : Ops := [.const ⟨32, by decide⟩ 1]

def gate : Text := .ifPos ⟨36, by decide⟩ improve (block refresh)

def scanBody : Text := .seq (block compareOps) gate

def scanText : Text := .seq (block minInit) (.whilePos ⟨34, by decide⟩ scanBody)

/-- Publish rank and source pointer at the Pivot ports, preserving 51 and 52. -/
def publishOps : Ops :=
  [.mul ⟨50, by decide⟩ ⟨211, by decide⟩ ⟨32, by decide⟩,
   .mul ⟨53, by decide⟩ ⟨33, by decide⟩ ⟨211, by decide⟩,
   .add ⟨53, by decide⟩ ⟨214, by decide⟩ ⟨53, by decide⟩]

def text : Text :=
  .seq (.seq unitsText ScoreRAM.tableText) (.seq scanText (block publishOps))

def program (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem size : (lowered text).size = 87 := rfl

def unitsTicks (n : ℕ) := 5 + (n*n*(7+3)+3)
def scanTicks (u : ℕ) := 4 + ((u-1)*(9+3)+3)
def ticks (m n k : ℕ) := unitsTicks n + tableTicks (n+k) m n + (scanTicks (n+k) + 3)
def budget (m n k : ℕ) := 48 * ((n+k+1)*(m+1)*(n+1))

theorem rate (m n k : ℕ) : ticks m n k ≤ budget m n k := by
  have b := (table_rate (n+k) m n).2
  have u : n+k+1 ≤ (n+k+1)*(m+1) := Nat.le_mul_of_pos_right (n+k+1) (Nat.succ_pos m)
  have nn : n*n ≤ (n+k+1)*(m+1)*(n+1) := Nat.mul_le_mul (show n ≤ (n+k+1)*(m+1) by omega) (Nat.le_succ n)
  have c : (n+k+1)*(m+1) ≤ (n+k+1)*(m+1)*(n+1) := Nat.le_mul_of_pos_right ((n+k+1)*(m+1)) (Nat.succ_pos n)
  unfold ticks unitsTicks scanTicks budget
  omega

def unitsWrites (a n : ℕ) := (rg 120 6 ∪ {215,256}) ∪ rg a (n*n)

def scanWrites : Finset ℕ := minWrites ∪ {50,53}

def writes (a out n k : ℕ) := (unitsWrites a n ∪ tableWrites out (n+k)) ∪ scanWrites

theorem mem_unitsWrites {i a n : ℕ} :
    i ∈ unitsWrites a n ↔ (120 ≤ i ∧ i < 126 ∨ i = 215 ∨ i = 256) ∨ a ≤ i ∧ i < a+n*n := by
  simp only [unitsWrites, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

theorem mem_scanWrites {i : ℕ} :
    i ∈ scanWrites ↔ (32 ≤ i ∧ i < 38 ∨ i = 220 ∨ i = 256) ∨ i = 50 ∨ i = 53 := by
  simp only [scanWrites, Finset.mem_union, mem_minWrites, Finset.mem_insert, Finset.mem_singleton]

theorem mem_writes {i a out n k : ℕ} :
    i ∈ writes a out n k ↔
      (20 ≤ i ∧ i < 38 ∨ i = 50 ∨ i = 53 ∨ 120 ≤ i ∧ i < 126 ∨
        i = 202 ∨ i = 215 ∨ i = 220 ∨ i = 256) ∨
      a ≤ i ∧ i < a+n*n ∨ out ≤ i ∧ i < out+(n+k) := by
  simp only [writes, Finset.mem_union, mem_unitsWrites, mem_tableWrites, mem_scanWrites]
  omega

#print axioms unitsText
#print axioms scanText
#print axioms text
#print axioms program
#print axioms rate

end CVPRelease.ShortestRAM
