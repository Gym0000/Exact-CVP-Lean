import ExactCVP.ReleaseBlockABI
import ExactCVP.ReleaseWalk

/-!
# Fixed padded query generator

The only variable-length control flow is a countdown over the padded square.
At each offset the machine emits three words in separate output planes.
Register 30 counts remaining offsets. Registers 20–29 survive the loop.
-/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

/-- Form the square for the loop and the Euclidean modulus for the hash. -/
def powerOps : Ops :=
  [.mul r[30] r[211] r[211],
   .mul r[29] r[30] r[30],
   .mul r[29] r[29] r[29],
   .mul r[29] r[29] r[30],
   .mul r[29] r[29] r[214]]

/-- Form constants, the padding cutoff and the other two input bases. -/
def sourceOps : Ops :=
  [.const r[20] 1, .const r[21] 0,
   .add r[22] r[211] r[210], .sub r[22] r[22] r[20],
   .mul r[23] r[210] r[210],
   .add r[24] r[212] r[23], .add r[25] r[24] r[23]]

/-- Establish the output stream descriptors and store the dimension. -/
def destOps : Ops :=
  [.add r[26] r[213] r[20],
   .add r[27] r[26] r[30], .add r[28] r[27] r[30],
   .add r[202] r[213] r[21],
   .add r[203] r[30] r[30], .add r[203] r[203] r[30], .add r[203] r[203] r[20],
   .store r[213] r[211]]

def setup : Text := .seq (block powerOps) (.seq (block sourceOps) (block destOps))

/-- Predecrement, then split the offset into a row and column. -/
def splitOps : Ops :=
  [.sub r[30] r[30] r[20],
   .ediv r[31] r[30] r[211], .emod r[32] r[30] r[211]]

/-- For each coordinate i, the quotient (P + N - 1 - i) / P is its
in-range indicator. Multiplication sends every padded coordinate to zero. -/
def gateOps : Ops :=
  [.sub r[33] r[22] r[31], .ediv r[33] r[33] r[211], .mul r[33] r[31] r[33],
   .sub r[34] r[22] r[32], .ediv r[34] r[34] r[211], .mul r[34] r[32] r[34]]

/-- Linearize both orientations in the smaller input square. -/
def offsetOps : Ops :=
  [.mul r[35] r[33] r[210], .add r[35] r[35] r[34],
   .mul r[36] r[34] r[210], .add r[36] r[36] r[33]]

def indices : Text := .seq (block splitOps) (.seq (block gateOps) (block offsetOps))

def readOps (src off : Fin 256) : Ops :=
  [.add r[40] src off, .load r[40] r[40]]

/-- Divide by the supplied shift factor, subtract the target, hash with
signed Euclidean remainder, then subtract the test value. BC and AC
select the zero register for both subtractions. -/
def hashOps (goal test : Fin 256) : Ops :=
  [.ediv r[40] r[40] r[242], .sub r[40] r[40] goal,
   .mul r[40] r[215] r[40], .emod r[40] r[40] r[29],
   .ediv r[40] r[40] r[214], .sub r[40] r[40] test]

def writeOps (dst : Fin 256) : Ops :=
  [.add r[41] dst r[30], .store r[41] r[40]]

def cell (src off dst goal test : Fin 256) : Text :=
  .seq (block (readOps src off)) (.seq (block (hashOps goal test)) (block (writeOps dst)))

def ab : Text := cell r[212] r[35] r[26] r[243] r[244]
def bc : Text := cell r[24] r[35] r[27] r[21] r[21]
def ac : Text := cell r[25] r[36] r[28] r[21] r[21]

def body : Text := .seq indices (.seq ab (.seq bc ac))

/-- One closed deterministic text for all dimensions and descriptors. -/
def program : Text := .seq setup (.whilePos r[30] body)

theorem program_clean : coinFree (lowered program) = true := rfl
theorem program_size : (lowered program).size = 68 := rfl

/-- Include the final failed guard and the two transfers at every successful guard. -/
def ticks (P : ℕ) : ℕ := 20 + (P*P * (43+3) + 3)

theorem ticks_eq (P : ℕ) : ticks P = 23 + 46*P^2 := by
  unfold ticks
  ring

theorem ticks_le (P : ℕ) : ticks P ≤ 46*(1+P^2) := by
  rw [ticks_eq]
  omega

/-- A data width in addition to the library's address and control allowance. -/
def width (B : ℕ) : ℕ := 11*B + 1

/-- Only the two output descriptors and the used low registers are reserved. -/
def scratch : Finset ℕ := rg 20 17 ∪ {40,41,202,203,256}

def writes (dst P : ℕ) : Finset ℕ := scratch ∪ rg dst (OutStream.zwtCount P)

theorem mem_scratch {i : ℕ} : i ∈ scratch ↔
    (20 ≤ i ∧ i < 37) ∨ i = 40 ∨ i = 41 ∨ i = 202 ∨ i = 203 ∨ i = 256 := by
  simp only [scratch, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

theorem mem_writes {i dst P : ℕ} : i ∈ writes dst P ↔
    i ∈ scratch ∨ dst ≤ i ∧ i < dst + (1 + 3*(P*P)) := by
  simp only [writes, Finset.mem_union, mem_rg, OutStream.zwtCount]

/-- Addresses may be adjacent, in either order, and may reach the window end. -/
structure Layout (W : Window) (N P base dst : ℕ) : Prop where
  srcLow : 256 < base
  dstLow : 256 < dst
  srcEnd : base + 3*(N*N) ≤ W.hi
  dstEnd : dst + OutStream.zwtCount P ≤ W.hi
  sep : Disjoint (rg base (3*(N*N))) (rg dst (OutStream.zwtCount P))

/-- All widths count magnitude bits. No bound on the old contents of any
temporary, output field or unused cell occurs in this interface. -/
structure Widths {N : ℕ} (x : Block N) (P D r l target : ℕ) (rhs : ℤ) (B : ℕ) : Prop where
  dim : N.size ≤ B
  side : P.size ≤ B
  denom : D.size ≤ B
  multiplier : r.size ≤ B
  shift : (2^l : ℕ).size ≤ B
  goal : target.size ≤ B
  test : bits rhs ≤ B
  entries : Fits x B

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.program
#print axioms CVPRelease.HashBlock.program_clean
#print axioms CVPRelease.HashBlock.program_size
#print axioms CVPRelease.HashBlock.ticks_eq
