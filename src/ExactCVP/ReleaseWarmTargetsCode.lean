import ExactCVP.ReleaseWarmTargetsArithmetic
import RSA.RAM.Lib.Compose.Loop

/-!
# Fixed returning RAM text and its ABI

* 200 and 201 are the tape base and column count, as in `TapeRAM.full_tape`.
* 202 and 203 point to the next row of B and next entry of t. Each rational
  occupies two words, numerator first, with rows consecutive and unpadded.
* 204 and 205 point to the next pairs of the first and second output arrays.
* 207 counts remaining rows. The four cursors advance and the count falls to zero.
* The scalar scratch bank, 210–211 and the compiler control cell may be dirty.
  206 and 208 are untouched, so the tape descriptors survive the computation.

The one-row entry uses exactly the same ABI and consumes one positive count.
The column loop starts over at the tape base on each row.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem

/-- Zero over one, constant one, fresh tape cursor and remaining columns. -/
def seedOps : Ops :=
  [.const r[20] 0, .const r[21] 1, .const r[25] 1,
   .add r[26] r[200] r[20], .add r[27] r[201] r[20]]

/-- Load a numerator and denominator into 22 and 23 and advance the given cursor. -/
def fetch (ptrReg : Fin 256) : Ops :=
  [.load r[22] ptrReg, .add ptrReg ptrReg r[25],
   .load r[23] ptrReg, .add ptrReg ptrReg r[25]]

def readOps : Ops := fetch r[202]

def bitOps : Ops :=
  [.load r[24] r[26], .add r[26] r[26] r[25], .sub r[27] r[27] r[25],
   .sub r[24] r[24] r[25]]

/-- Replace x/y by (x*d - a*digit*y)/(y*d). The old y is used before it changes. -/
def crossOps : Ops :=
  [.mul r[22] r[22] r[24], .mul r[22] r[22] r[21],
   .mul r[20] r[20] r[23], .sub r[20] r[20] r[22], .mul r[21] r[21] r[23]]

def column : Text := .seq (block readOps) (.seq (block bitOps) (block crossOps))
def scan : Text := .whilePos r[27] column
def foldRow : Text := .seq (block seedOps) scan

def twiceOps : Ops := [.add r[21] r[21] r[21]]
def second : Text := .seq (block twiceOps) Scalar.normCore

/-- Save the canonical second answer across the second call to the scalar library. -/
def saveOps : Ops :=
  [.const r[25] 0, .add r[210] r[20] r[25], .add r[211] r[21] r[25], .const r[25] 1]

def targetOps : Ops := fetch r[203]

def sumOps : Ops :=
  [.mul r[22] r[22] r[21], .mul r[20] r[20] r[23],
   .add r[20] r[22] r[20], .mul r[21] r[21] r[23]]

def first : Text :=
  .seq (block saveOps) (.seq (block targetOps) (.seq (block sumOps) Scalar.normCore))

def compute : Text := .seq foldRow (.seq second first)

def putFirst : Ops :=
  [.const r[25] 1, .store r[204] r[20], .add r[204] r[204] r[25],
   .store r[204] r[21], .add r[204] r[204] r[25]]

def putSecond : Ops :=
  [.store r[205] r[210], .add r[205] r[205] r[25], .store r[205] r[211],
   .add r[205] r[205] r[25], .sub r[207] r[207] r[25]]

def commitRow : Text := .seq (block putFirst) (block putSecond)
def row : Text := .seq compute commitRow
def targets : Text := .whilePos r[207] row

theorem targets_coinFree : coinFree (lowered targets) = true := rfl

def foldTicks (n : ℕ) := 5 + (n * (13 + 3) + 3)
def secondTicks (n b : ℕ) := 1 + (22 + 12 * halfBits n b)
def firstTicks (n b : ℕ) := 4 + (4 + (4 + (22 + 12 * width n b)))
def rowTicks (n b : ℕ) := (foldTicks n + (secondTicks n b + firstTicks n b)) + 10
def ticks (m n b : ℕ) := m * (rowTicks n b + 3) + 3

theorem ticks_eq (m n b : ℕ) :
    ticks m n b = m * (78 + 16*n + 12*(halfBits n b + width n b)) + 3 := by
  unfold ticks rowTicks firstTicks secondTicks foldTicks
  ring

/-- Three nested write allowances. The two outputs are the only indirect writes. -/
def folding := temps ∪ {202}
def computing := folding ∪ {203,210,211}
def scratch := computing ∪ {204,205,207}
def writes (u v m : ℕ) := scratch ∪ rg u (2*m) ∪ rg v (2*m)

theorem mem_folding {i : ℕ} : i ∈ folding ↔ (20 ≤ i ∧ i < 200) ∨ i = 256 ∨ i = 202 := by
  simp only [folding, Finset.mem_union, mem_temps, Finset.mem_singleton, or_assoc]

theorem mem_computing {i : ℕ} :
    i ∈ computing ↔ i ∈ folding ∨ i = 203 ∨ i = 210 ∨ i = 211 := by
  simp only [computing, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

theorem mem_scratch {i : ℕ} :
    i ∈ scratch ↔ i ∈ computing ∨ i = 204 ∨ i = 205 ∨ i = 207 := by
  simp only [scratch, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

theorem mem_writes {i u v m : ℕ} :
    i ∈ writes u v m ↔ i ∈ scratch ∨ (u ≤ i ∧ i < u+2*m) ∨ (v ≤ i ∧ i < v+2*m) := by
  simp only [writes, Finset.mem_union, mem_rg, or_assoc]

/-- Each equation is on a physical word, including for a zero numerator. -/
structure PairAt (s : Mem) (p : ℕ) (q : ℚ) : Prop where
  num : s p = q.num
  den : s (p+1) = (q.den : ℤ)

def ArrayAt {n : ℕ} (s : Mem) (p : ℕ) (a : Fin n → ℚ) : Prop :=
  ∀ i, PairAt s (p + 2*i.val) (a i)

def MatrixAt {m n : ℕ} (s : Mem) (p : ℕ) (B : Spec.Basis m n) : Prop :=
  ∀ i, ArrayAt s (p + 2*n*i.val) (B i)

theorem PairAt.keep {s z : Mem} {p : ℕ} {q : ℚ} (h : PairAt s p q)
    (same : ∀ i, p ≤ i → i < p+2 → z i = s i) : PairAt z p q :=
  ⟨(same _ le_rfl (by omega)).trans h.num, (same _ (by omega) (by omega)).trans h.den⟩

theorem ArrayAt.keep {s z : Mem} {p n : ℕ} {a : Fin n → ℚ} (h : ArrayAt s p a)
    (same : ∀ i, p ≤ i → i < p+2*n → z i = s i) : ArrayAt z p a :=
  fun j => (h j).keep fun i lo hi => same i (by omega) (by omega)

#print axioms row
#print axioms targets
#print axioms targets_coinFree
#print axioms ticks_eq

end CVPRelease.WarmTargets
