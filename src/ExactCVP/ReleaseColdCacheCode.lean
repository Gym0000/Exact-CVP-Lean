import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseGridInput
import ExactCVP.ReleaseWarmClear
import ExactCVP.ReleaseColumnRAM
import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-!
# One canonical chart for the cold trials

The two input slices may be separate. The free bank receives the transposed
rectangle and its target, then the residuals, then the complete cache.
Registers 200, 202 and 203 hold the column base and the two caller words
needed after the Gram call. Register 231 carries the canonical multiplier
through that call. No initial value of any temporary register is used.
-/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

def residual (f m n : ℕ) := RawCache.base f m n
def chart (f m n : ℕ) := RawCache.base (residual f m n) m n
def finish (f m n : ℕ) := RawCache.dest (residual f m n) m n

theorem residual_eq (f m n : ℕ) : residual f m n = f+n*m+m := by
  rw [residual, RawCache.base, Nat.succ_mul, Nat.add_assoc]

theorem finish_eq (f m n : ℕ) :
    finish f m n = f + 2*(m*n+m) + (n*n+3*n+1) := by
  unfold finish residual RawCache.dest RawCache.base CacheRAM.cells
  ring

/-- The signed widths of the two saved words are the only costs of caller
data outside the canonical instance and its addresses. -/
def width {m n : ℕ} (B : Basis m n) (t : Fin m → ℚ) (s : Memory) :=
  (cvpBits B t).length + bits (s 224) + bits (s 231)

def window (f m n w : ℕ) := RawCache.window (residual f m n) m n w

def openOps : Ops :=
  [.const r[20] 0, .add r[200] r[212] r[20], .add r[213] r[212] r[20],
   .add r[212] r[221] r[20], .add r[209] r[241] r[20], .add r[201] r[240] r[20],
   .mul r[40] r[241] r[240], .add r[43] r[222] r[241]]

/-- Subtract the saved column base from the advanced cursor to get the
size of the residual buffer, including the appended target. -/
def callOps : Ops :=
  [.const r[20] 0, .add r[202] r[224] r[20], .add r[203] r[231] r[20],
   .add r[210] r[241] r[20], .add r[211] r[213] r[20], .add r[212] r[200] r[20],
   .add r[216] r[240] r[20], .add r[231] r[220] r[20],
   .sub r[230] r[213] r[200], .add r[230] r[213] r[230]]

def advanceOps : Ops :=
  [.const r[20] 3, .add r[20] r[216] r[20], .mul r[20] r[216] r[20],
   .const r[21] 1, .add r[20] r[20] r[21], .add r[212] r[230] r[20]]

def returnOps : Ops :=
  [.const r[20] 0, .add r[226] r[200] r[20], .add r[227] r[230] r[20],
   .add r[220] r[231] r[20], .add r[224] r[202] r[20], .add r[231] r[203] r[20]]

def pack : Text := .seq (block openOps)
  (.seq WarmClear.transpose (WarmClear.copy r[43] r[209]))
def prepare : Text := .seq pack (block callOps)
def close : Text := .seq (block advanceOps) (block returnOps)
def text : Text := .seq prepare (.seq CacheRAM.fullText close)
def program := GramRAM.code text

def packTicks (m n : ℕ) := 8 + (WarmClear.scanTicks (n*m) + WarmClear.scanTicks m)
def ticks (m n : ℕ) := (packTicks m n + 10) + (CacheRAM.fullTicks m n + 12)
def size := (lowered text).size

theorem clean : coinFree (lowered text) = true := rfl
theorem length (pc : ℕ) : (program pc).length = size := GramRAM.code_length ..

theorem image (pc : ℕ) :
    program pc = GramRAM.code prepare pc ++
      (CacheRAM.fullProgram (pc+(lowered prepare).size) ++
        GramRAM.code close (pc+(lowered prepare).size+163)) := by
  change fragment ctl (.seq (lowered prepare)
    (.seq (lowered CacheRAM.fullText) (lowered close))) pc = _
  simp only [LinftySVP.Algorithm.Structured.fragment_seq, CacheRAM.full_size,
    CacheRAM.fullProgram, GramRAM.code]

def openWrites : Finset ℕ := {20,40,43,200,201,209,212,213}
def callWrites : Finset ℕ := {20,202,203,210,211,212,216,230,231}
def closeWrites : Finset ℕ := {20,21,212,220,224,226,227,231}
def packWrites (f m n : ℕ) := openWrites ∪ WarmClear.scanWrites f (residual f m n)
def beforeWrites (f m n : ℕ) := packWrites f m n ∪ callWrites
def writes (f m n : ℕ) := beforeWrites f m n ∪
  (CacheRAM.fullWrites (residual f m n) (chart f m n) m n ∪ closeWrites)

/-- The whole live header, including all eight trial counters and the
original flag descriptor. Only 220, 224 and 231 require restoration. -/
def held (i : ℕ) : Prop :=
  (44 ≤ i ∧ i < 200) ∨ (220 ≤ i ∧ i ≤ 224) ∨ (231 ≤ i ∧ i ≤ 255)

variable {f m n p q i w : ℕ} {B : Basis m n} {t : Fin m → ℚ} {s u : Memory}

theorem mem_pack : i ∈ packWrites f m n ↔
    (i = 20 ∨ 30 ≤ i ∧ i ≤ 40 ∨ i = 43 ∨ i = 200 ∨ i = 201 ∨ i = 209 ∨
      i = 212 ∨ i = 213 ∨ i = 256) ∨ f ≤ i ∧ i < residual f m n := by
  simp only [packWrites, Finset.mem_union, WarmClear.mem_scan, openWrites,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_writes : i ∈ writes f m n ↔
    (20 ≤ i ∧ i < 28) ∨ (30 ≤ i ∧ i ≤ 40) ∨ i = 43 ∨ (200 ≤ i ∧ i ≤ 203) ∨
    (209 ≤ i ∧ i ≤ 216) ∨ i = 220 ∨ (224 ≤ i ∧ i ≤ 228) ∨ i = 230 ∨ i = 231 ∨
    i = 256 ∨ (f ≤ i ∧ i < finish f m n) := by
  have lo : f ≤ residual f m n := Nat.le_add_right ..
  have hi : residual f m n ≤ finish f m n :=
    (Nat.le_add_right _ ((n+1)*m)).trans (Nat.le_add_right ..)
  simp only [writes, beforeWrites, Finset.mem_union, mem_pack, callWrites, closeWrites,
    Finset.mem_insert, Finset.mem_singleton, chart, RawCache.mem_full, finish] at hi ⊢
  omega

/-- Entry data. Both addresses are words of the machine and each slice
may end exactly at the frontier. There is no assumption about old caches. -/
structure Input (p q f : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  rank : s 240 = (n : ℤ)
  rows : s 241 = (m : ℤ)
  scale : s 220 = (Twice.inputDen B t : ℤ)
  matrixPtr : s 221 = (p : ℤ)
  targetPtr : s 222 = (q : ℤ)
  cursor : s 212 = (f : ℤ)
  matrixHigh : 265 ≤ p
  targetHigh : 265 ≤ q
  matrixEnd : p+m*n ≤ f
  targetEnd : q+m ≤ f
  matrix : TableAt s p (ScoreRAM.clearedX B t)
  target : RowAt s q (ScoreRAM.clearedV B t)
  clean : Guest.Clean f s

theorem Input.high (h : Input p q f B t s) : 265 ≤ f :=
  h.targetHigh.trans ((Nat.le_add_right ..).trans h.targetEnd)

theorem score_columns (B : Basis m n) (t : Fin m → ℚ) :
    ScoreRAM.clearedX B t = fun i j => columns B t j i := by
  funext i j
  unfold ScoreRAM.clearedX columns
  rw [Twice.inputDen_eq]

theorem score_rhs (B : Basis m n) (t : Fin m → ℚ) :
    ScoreRAM.clearedV B t = rhs B t := by
  funext i
  unfold ScoreRAM.clearedV rhs
  rw [Twice.inputDen_eq]

theorem layout (hf : 265 ≤ f) (m n w : ℕ) :
    CacheRAM.Layout (window f m n w) (residual f m n) f (chart f m n) m n := by
  have hp : f ≤ residual f m n := Nat.le_add_right ..
  have ha : residual f m n ≤ chart f m n := Nat.le_add_right ..
  have hd : chart f m n ≤ finish f m n := Nat.le_add_right ..
  exact ⟨by omega, by omega, by omega, hd, ha.trans hd, le_rfl,
    apart_disjoint (.inl le_rfl), apart_disjoint (.inl ha)⟩

theorem spare (f m n w : ℕ) : w ≤ ((window f m n w).env 0).width := by
  apply le_trans _ (ColumnRAM.env_width _)
  simp only [window, RawCache.window, GramActual.field]
  omega

theorem prepare_size : (lowered prepare).size = 64 := rfl
theorem size_eq : size = 239 := rfl
#print axioms program
#print axioms image
#print axioms mem_writes
#print axioms layout
end CVPRelease.ColdCache
