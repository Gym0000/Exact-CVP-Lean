import ExactCVP.ReleasePickScanExact

/-!
# Fixed returning programs

Both programs read numerator base and stride in 200–201, denominator
base and stride in 202–203 and suffix length m in 204. Array locations
are base + index * stride in words. The two read-only views may overlap.

* `scan` reads budget, scale numerator and scale denominator in 30–32.
  It returns the cut in 20, with 21 exhausted. Register 22 retains the
  right factor, 23 holds one, 24–25 address the words, 26–27 hold the
  cross products and 28 the signed difference.
* `pair` reads n, N, R and the two variance words in 205–209. It returns
  lower cut in 33, upper cut in 20 and natural gap in 34. It uses 30–32
  for both calls, 35–36 for N⁴ and N⁸ and 37 for zero.
* Both use the compiler's transfer register 256. No indirect writes occur.
  No input value is required at any scratch or output register.
-/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


def startOps : Ops :=
  [.const r[20] 0, .add r[21] r[204] r[20], .const r[23] 1,
   .add r[22] r[30] r[30], .mul r[22] r[22] r[22], .mul r[22] r[22] r[31]]

def addressOps : Ops :=
  [.mul r[24] r[20] r[201], .add r[24] r[200] r[24],
   .mul r[25] r[20] r[203], .add r[25] r[202] r[25]]

def testOps : Ops :=
  [.load r[26] r[24], .mul r[26] r[26] r[32],
   .load r[27] r[25], .mul r[27] r[22] r[27], .sub r[28] r[26] r[27]]

def advanceOps : Ops := [.add r[20] r[20] r[23], .sub r[21] r[21] r[23]]

def branch : Text := .ifPos r[28] (.atom (.const r[21] 0)) (block advanceOps)
def body : Text := .seq (block addressOps) (.seq (block testOps) branch)
def loop : Text := .whilePos r[21] body
def scan : Text := .seq (block startOps) loop

def lowerOps : Ops :=
  [.mul r[35] r[206] r[206], .mul r[35] r[35] r[35], .mul r[36] r[35] r[35],
   .const r[30] 1, .mul r[31] r[208] r[207], .mul r[32] r[209] r[36]]

def upperOps : Ops :=
  [.const r[37] 0, .add r[33] r[20] r[37], .add r[30] r[205] r[37],
   .mul r[31] r[31] r[35], .add r[32] r[209] r[37]]

/-- Saturation implements natural subtraction even when n is zero. -/
def clamp : Text := .ifPos r[34] .skip (.atom (.const r[34] 0))
def gapText : Text := .seq (.atom (.sub r[34] r[20] r[33])) clamp
def pair : Text :=
  .seq (block lowerOps) (.seq scan (.seq (block upperOps) (.seq scan gapText)))

def scanWrites : Finset ℕ := {20,21,22,23,24,25,26,27,28,256}
def pairWrites : Finset ℕ := scanWrites ∪ {30,31,32,33,34,35,36,37}

theorem mem_scan {r : ℕ} : r ∈ scanWrites ↔ (20 ≤ r ∧ r ≤ 28) ∨ r = 256 := by
  simp only [scanWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_pair {r : ℕ} :
    r ∈ pairWrites ↔ (20 ≤ r ∧ r ≤ 28) ∨ (30 ≤ r ∧ r ≤ 37) ∨ r = 256 := by
  simp only [pairWrites, Finset.mem_union, mem_scan, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem subset_pair : scanWrites ⊆ pairWrites := Finset.subset_union_left

/-- At most five steps for the comparison branch and three for each
loop edge, including the last transfer out of the loop. -/
def scanTicks (visits : ℕ) := 6 + (visits * (4 + (5 + 5) + 3) + 3)
def pairTicks (lo hi : ℕ) := 6 + (scanTicks lo + (5 + (scanTicks hi + (1 + 4))))

theorem scanTicks_eq (v : ℕ) : scanTicks v = 9 + 17*v := by unfold scanTicks; omega
theorem pairTicks_eq (v w : ℕ) : pairTicks v w = 34 + 17*(v+w) := by
  rw [pairTicks, scanTicks_eq, scanTicks_eq]
  omega

theorem scan_clean : coinFree (lowered scan) = true := rfl
theorem pair_clean : coinFree (lowered pair) = true := rfl
theorem scan_size : (lowered scan).size = 26 := rfl
theorem pair_size : (lowered pair).size = 68 := rfl

#print axioms scan
#print axioms pair
#print axioms scanWrites
#print axioms pairWrites
#print axioms scanTicks
#print axioms pairTicks

end CVPRelease.PickScan
