import ExactCVP.ReleaseBackRAM
import ExactCVP.ReleaseBacksolveReduction

/-!
# The physical change of coordinates for one size reduction

Words 230, 231 and 232 hold the dimension, cache base and output base.
233 holds one, 234 counts the remaining columns, 235 counts rows down,
236 computes the signed result, 237 reads the correction and 238 addresses
the output. Word 239 publishes the exclusive end, including the work row.
The backsolve preserves its header, so only the cut and target vary.
-/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

open RSA.Machine.Primitives

def initOps : Ops :=
  [.const ⟨233, by decide⟩ 1,
   .mul ⟨234, by decide⟩ ⟨230, by decide⟩ ⟨233, by decide⟩,
   .mul ⟨214, by decide⟩ ⟨230, by decide⟩ ⟨230, by decide⟩,
   .add ⟨214, by decide⟩ ⟨232, by decide⟩ ⟨214, by decide⟩,
   .add ⟨239, by decide⟩ ⟨214, by decide⟩ ⟨230, by decide⟩,
   .mul ⟨210, by decide⟩ ⟨230, by decide⟩ ⟨233, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨231, by decide⟩ ⟨233, by decide⟩,
   .mul ⟨215, by decide⟩ ⟨230, by decide⟩ ⟨233, by decide⟩,
   .const ⟨217, by decide⟩ 0]

def selectOps : Ops :=
  [.sub ⟨211, by decide⟩ ⟨230, by decide⟩ ⟨234, by decide⟩,
   .add ⟨213, by decide⟩ ⟨231, by decide⟩ ⟨211, by decide⟩]

def startOps : Ops := [.mul ⟨235, by decide⟩ ⟨230, by decide⟩ ⟨233, by decide⟩]

/-- Total integer division gives zero at 0/0 and one at every other x/x.
Subtracting this quotient from one forms the diagonal indicator. -/
def deltaOps : Ops :=
  [.sub ⟨235, by decide⟩ ⟨235, by decide⟩ ⟨233, by decide⟩,
   .sub ⟨236, by decide⟩ ⟨235, by decide⟩ ⟨211, by decide⟩,
   .ediv ⟨236, by decide⟩ ⟨236, by decide⟩ ⟨236, by decide⟩,
   .sub ⟨236, by decide⟩ ⟨233, by decide⟩ ⟨236, by decide⟩]

def valueOps : Ops :=
  [.add ⟨237, by decide⟩ ⟨214, by decide⟩ ⟨235, by decide⟩,
   .load ⟨237, by decide⟩ ⟨237, by decide⟩,
   .sub ⟨236, by decide⟩ ⟨236, by decide⟩ ⟨237, by decide⟩]

def storeOps : Ops :=
  [.mul ⟨238, by decide⟩ ⟨235, by decide⟩ ⟨230, by decide⟩,
   .add ⟨238, by decide⟩ ⟨232, by decide⟩ ⟨238, by decide⟩,
   .add ⟨238, by decide⟩ ⟨238, by decide⟩ ⟨211, by decide⟩,
   .store ⟨238, by decide⟩ ⟨236, by decide⟩]

def advanceOps : Ops := [.sub ⟨234, by decide⟩ ⟨234, by decide⟩ ⟨233, by decide⟩]

def scatterBody : Text := .seq (.seq (block deltaOps) (block valueOps)) (block storeOps)

def scatterText : Text :=
  .seq (block startOps) (.whilePos ⟨235, by decide⟩ scatterBody)

def columnBody : Text := .seq (.seq (block selectOps) BackRAM.backText)
  (.seq scatterText (block advanceOps))

/-- The same returning program is used at all dimensions and cache widths. -/
def passText : Text := .seq (block initOps) (.whilePos ⟨234, by decide⟩ columnBody)

def passProgram (pc : ℕ) : Code := fragment ctl (lowered passText) pc

theorem pass_clean : coinFree (lowered passText) = true := rfl
theorem pass_size : (lowered passText).size = 91 := rfl

def scatterTicks (n : ℕ) := 1 + (n*(11+3)+3)

def columnTicks (n j : ℕ) := (2 + BackRAM.backTicks n j) + (scatterTicks n + 1)

/-- Cost of the loop starting with k columns left, including the exit. -/
def loopTicks (n : ℕ) : ℕ → ℕ
  | 0 => 3
  | k+1 => 1 + columnTicks n (n-(k+1)) + 2 + loopTicks n k

def passTicks (n : ℕ) := 9 + loopTicks n n

theorem column_ticks (n j : ℕ) :
    columnTicks n j + 3 = 20*n + 22 + j*(10*n+30) := by
  rw [columnTicks, BackRAM.ticks_eq, scatterTicks]
  ring

/-- Doubling avoids truncated division in the exact triangular sum. -/
theorem loop_ticks {n k : ℕ} (hk : k ≤ n) :
    2 * loopTicks n k + k*(k+1)*(10*n+30) =
      6 + 2*k*(20*n+22+n*(10*n+30)) := by
  induction k with
  | zero => simp [loopTicks]
  | succ k ih =>
    have h := column_ticks n (n-(k+1))
    have eq : (n-(k+1)) + (k+1) = n := Nat.sub_add_cancel hk
    rw [loopTicks]
    linear_combination ih (Nat.le_of_succ_le hk) + 2 * h + 2 * (10*n+30) * eq

theorem ticks_eq (n : ℕ) : passTicks n = 5*n^3 + 30*n^2 + 7*n + 12 := by
  have h := loop_ticks (le_refl n)
  unfold passTicks
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  linarith

#print axioms passText
#print axioms passProgram
#print axioms ticks_eq

end CVPRelease.SizePass
