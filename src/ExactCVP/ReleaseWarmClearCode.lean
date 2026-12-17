import ExactCVP.ReleaseWarmClearCopy

/-!
# The fixed program and memory layout

The warm return descriptors in 200–207 remain live. Register 209 holds
the saved height, and 213 is the only allocation cursor. Each side appends
the rational fields, the row-major integer data, the column-major integer
data, and a private copy of its scale. The following call may reuse 220.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

def scoreBase (p m n : ℕ) := p + 2*(m*n+m)
def gramBase (p m n : ℕ) := scoreBase p m n + (m*n+m)
def scaleAt (p m n : ℕ) := gramBase p m n + (m*n+m)
def afterSide (p m n : ℕ) := scaleAt p m n + 1

def leftBase (f n : ℕ) := f+n
def rightBase (f m n : ℕ) := afterSide (leftBase f n) m n
def limit (f m n : ℕ) := afterSide (rightBase f m n) m n

theorem after_eq (p m n : ℕ) : afterSide p m n = p + 4*(m*n+m) + 1 := by
  unfold afterSide scaleAt gramBase scoreBase
  omega

theorem limit_eq (f m n : ℕ) : limit f m n = f + n + 8*(m*n+m) + 2 := by
  rw [limit, rightBase, leftBase, after_eq, after_eq]
  omega

def sizeOps : Ops :=
  [.mul r[40] r[209] r[201], .add r[41] r[40] r[40],
   .add r[42] r[209] r[209], .add r[210] r[40] r[209]]

def descOps : Ops :=
  [.const r[43] 0, .add r[211] r[213] r[43],
   .add r[43] r[210] r[210], .add r[212] r[211] r[43]]

def header : Text := .seq (block sizeOps) (block descOps)
def stage (e : Fin 256) : Text :=
  .seq header (.seq (copy r[202] r[41]) (copy e r[42]))

/-- Reserve the newly cleared table. Register 43 is its end and hence also
the end of the target slice copied after transposing the matrix. -/
def reserveOps : Ops :=
  [.add r[43] r[212] r[210], .add r[213] r[212] r[210]]

def packGram : Text := .seq (block reserveOps) (.seq transpose (copy r[43] r[209]))

def closeOps : Ops :=
  [.store r[213] r[220], .const r[43] 1, .add r[213] r[213] r[43]]

def side (e : Fin 256) : Text :=
  .seq (stage e) (.seq DenomRAM.denomText (.seq packGram (block closeOps)))

/-- One closed deterministic fragment, independent of both dimensions and all data. -/
def text : Text := .seq shift (.seq (side r[204]) (side r[205]))
def code (pc : ℕ) : Program := TapeRAM.image text pc

def stageTicks (m n : ℕ) := 8 + (scanTicks (2*(m*n)) + scanTicks (2*m))
def packTicks (m n : ℕ) := 2 + (scanTicks (n*m) + scanTicks m)
def sideTicks (m n : ℕ) :=
  stageTicks m n + (DenomRAM.ticks (m*n+m) + (packTicks m n + 3))
def ticks (m n : ℕ) := scanTicks n + (sideTicks m n + sideTicks m n)

theorem scan_ticks (l : ℕ) : scanTicks l = 13*l + 11 := by
  unfold scanTicks moveTicks
  omega

theorem ticks_eq (m n : ℕ) : ticks m n = 13*n + 122*(m*n+m) + 145 := by
  simp only [ticks, sideTicks, stageTicks, packTicks, scan_ticks, DenomRAM.ticks_eq,
    Nat.mul_comm n m]
  omega

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 293 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 293 :=
  (LinftySVP.Algorithm.Structured.fragment_length ..).trans text_size

variable {W : Window} {s : Memory} {p m n : ℕ}

structure Sizes (m n : ℕ) (s : Memory) : Prop where
  rect : s 40 = ((m*n : ℕ) : ℤ)
  mat : s 41 = ((2*(m*n) : ℕ) : ℤ)
  tgt : s 42 = ((2*m : ℕ) : ℤ)
  len : s 210 = ((m*n+m : ℕ) : ℤ)

structure Header (p m n : ℕ) (s : Memory) : Prop extends Sizes m n s where
  raw : s 211 = (p : ℤ)
  dst : s 212 = (scoreBase p m n : ℤ)
  next : s 213 = (p : ℤ)

def headRegs : Finset ℕ := {40,41,42,43,210,211,212}

theorem size_exact (room : 257 < W.hi) (hn : n ≤ W.hi) (cap : m*n+m ≤ W.hi)
    (height : s 209 = (m : ℤ)) (cols : s 201 = (n : ℤ)) :
    ∃ u, ExactRun W (block sizeOps) s u 4 {40,41,42,210} ∧ Sizes m n u := by
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word hn
  have wr : bits ((m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W sizeOps s := by
    simp [sizeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, height, cols, wm, wn, wr]
    omega
  have written : writesIn {40,41,42,210} sizeOps s := by
    simp [sizeOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe written, ?_⟩
  constructor <;> simp [sizeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    height, cols, two_mul]

theorem desc_exact (low : 257 < p) (cap : scoreBase p m n ≤ W.hi)
    (h : Sizes m n s) (next : s 213 = (p : ℤ)) :
    ∃ u, ExactRun W (block descOps) s u 4 {43,211,212} ∧ Header p m n u := by
  unfold scoreBase at cap
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wl : bits (s 210) ≤ (W.env 0).width := by rw [h.len]; exact address_word (by omega)
  have wd : bits (s 210 + s 210) ≤ (W.env 0).width := by
    rw [h.len, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W descOps s := by
    simp [descOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, next, wp, wl, wd]
    omega
  have written : writesIn {43,211,212} descOps s := by
    simp [descOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe written, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;>
    simp [descOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, next, h.rect,
      h.mat, h.tgt, h.len, scoreBase, two_mul]

theorem header_exact (low : 257 < p) (hn : n ≤ W.hi) (cap : scoreBase p m n ≤ W.hi)
    (height : s 209 = (m : ℤ)) (cols : s 201 = (n : ℤ)) (next : s 213 = (p : ℤ)) :
    ∃ u, ExactRun W header s u 8 headRegs ∧ Header p m n u := by
  have room := cap
  unfold scoreBase at room
  obtain ⟨v, first, sizes⟩ := size_exact (by omega) hn (by omega) height cols
  obtain ⟨u, last, args⟩ := desc_exact low cap sizes ((first.frame _ (by decide)).trans next)
  exact ⟨u, (first.enlarge (by decide : ({40,41,42,210} : Finset ℕ) ⊆ headRegs)).seq
    (last.enlarge (by decide)), args⟩

#print axioms text
#print axioms code
#print axioms ticks
#print axioms header_exact

end CVPRelease.WarmClear
