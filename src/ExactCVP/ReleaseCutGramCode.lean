import ExactCVP.ReleaseGramActual

/-!
# The fixed Gram prefix program

Register 216 counts the columns after the current pivot, including the
target. Register 217 counts visits to the outer loop. The last block of
each ordinary Gram stage sets 25 to one, so one subtraction suffices.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramRAM
open RSA.Machine.Primitives

def decrement : Ops := [.sub ⟨217, by decide⟩ ⟨217, by decide⟩ ⟨25, by decide⟩]
def body : Text := .seq stageText (block decrement)
def loopText : Text := .whilePos ⟨217, by decide⟩ body
def cutText : Text := .seq copyText loopText
def cutProgram := code cutText

theorem size : (lowered cutText).size = 86 := rfl
theorem length (pc : ℕ) : (cutProgram pc).length = 86 := (code_length _ _).trans size
theorem clean : coinFree (lowered cutText) = true := rfl

/-- The gap is the number of basis columns still active at return. -/
def loopTicks (m gap : ℕ) : ℕ → ℕ
  | 0 => 3
  | l+1 => 1 + (stageTicks m (gap+(l+1)) + 1) + 2 + loopTicks m gap l

def ticks (m n k : ℕ) := copyTicks m n + loopTicks m (n-k) k

theorem loop_rate (m gap k : ℕ) :
    2 * loopTicks m gap k =
      k*(2*gap+k+1)*(23*m+17) + 2*k*(10*m+25) + 6 := by
  induction k with
  | zero => simp [loopTicks]
  | succ k ih =>
    rw [loopTicks, stage_rate, Nat.mul_add, ih]
    ring

/-- Exact duration, including the copy and the final failed test.
The successive batch lengths are n, n-1, ..., n-k+1. -/
theorem rate (m n k : ℕ) :
    2 * ticks m n k = 16*((n+1)*m) +
      k*(2*(n-k)+k+1)*(23*m+17) + 2*k*(10*m+25) + 18 := by
  rw [ticks, Nat.mul_add, loop_rate, copyTicks]
  ring

theorem zero_ticks (m n : ℕ) : ticks m n 0 = 8*((n+1)*m)+9 := by
  rw [ticks, loopTicks, copyTicks]
  ring

/-- Relative to a full loop, the part before the cut pays one extra
instruction per pivot and has its own exit test. -/
theorem split_ticks (m : ℕ) {n k : ℕ} (hk : k ≤ n) :
    ticks m n k + gramTicks m (n-k) = fullTicks m n + k + 3 := by
  suffices h : ∀ g j, loopTicks m g j + gramTicks m g = gramTicks m (g+j) + j + 3 by
    rw [ticks, fullTicks, Nat.add_assoc, h, Nat.sub_add_cancel hk]
    omega
  intro g j
  induction j with
  | zero => simp only [loopTicks, Nat.add_zero]; omega
  | succ j ih =>
    rw [loopTicks, ← Nat.add_assoc g j 1]
    conv_rhs => rw [gramTicks]
    omega

theorem full_ticks (m n : ℕ) : ticks m n n = fullTicks m n + n := by
  have h := split_ticks m (le_refl n)
  rw [Nat.sub_self, gramTicks] at h
  omega

def loopWrites (p m n : ℕ) := insert 217 (gramWrites p m n)
def writes (p m n : ℕ) := insert 217 (fullWrites p m n)

theorem loop_sub (p m n : ℕ) : loopWrites p m n ⊆ writes p m n :=
  Finset.insert_subset_insert 217 (gram_sub_full p m n)

theorem mem_writes {a p m n : ℕ} :
    a ∈ writes p m n ↔ a = 217 ∨
      ((20 ≤ a ∧ a < 28) ∨ (211 ≤ a ∧ a ≤ 216) ∨ a = 220 ∨ a = 256) ∨
        (p ≤ a ∧ a < p+(n+1)*m) := by
  rw [writes, Finset.mem_insert, fullWrites, stageWrites, Finset.mem_union,
    mem_stageLocal, mem_rg]

#print axioms decrement
#print axioms body
#print axioms loopText
#print axioms cutText
#print axioms cutProgram
#print axioms clean
#print axioms rate
#print axioms split_ticks
#print axioms full_ticks
end CVPRelease.CutGram
