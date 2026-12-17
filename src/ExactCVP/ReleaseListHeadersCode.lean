import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseListFuel
import ExactCVP.ReleaseGridInput
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseForestArgs

/-!
# Fixed list header images

The selector belongs to the compiler. In all three images register 181 first
receives the selected base. Only the two warm images advance it over a
header-stripped array of rational pairs. No caller supplies a stride.
-/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory Program bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WarmClear (scoreBase gramBase scaleAt)

inductive Variant where
  | direct
  | left
  | right

/-- The five sources which depend on the image. -/
structure Slots where
  base : Fin 256
  cache : Fin 256
  split : Fin 256
  exponent : Fin 256
  count : Fin 256

def slots : Variant → Slots
  | .direct => ⟨r[221], r[227], r[121], r[124], r[127]⟩
  | .left   => ⟨r[219], r[233], r[120], r[123], r[105]⟩
  | .right  => ⟨r[232], r[234], r[120], r[123], r[105]⟩

/-- The raw ratio and the signed margin are copied literally. -/
structure Args where
  F : ℕ
  p : ℕ
  moves : ℕ
  K : ℕ
  split : ℕ
  a : ℕ
  x : ℕ
  y : ℕ
  b : ℤ
  q : ℤ
  base : ℕ
  cache : ℕ

structure View where
  matrix : ℕ
  target : ℕ
  columns : ℕ
  D : ℕ

def shifted (base m n D : ℕ) : View :=
  ⟨scoreBase base m n, scoreBase base m n + m*n, gramBase base m n, D⟩

structure Ports (v : Variant) (m n : ℕ) (a : Args) (s : Memory) : Prop where
  free : s 212 = (a.F : ℤ)
  rows : s 241 = (m : ℤ)
  cols : s 240 = (n : ℤ)
  wire : s 239 = (a.p : ℤ)
  moves : s 224 = (a.moves : ℤ)
  count : s (slots v).count.val = (a.K : ℤ)
  split : s (slots v).split.val = (a.split : ℤ)
  exponent : s (slots v).exponent.val = (a.a : ℤ)
  x : s 152 = (a.x : ℤ)
  y : s 153 = (a.y : ℤ)
  b : s 154 = a.b
  q : s 155 = a.q
  cache : s (slots v).cache.val = (a.cache : ℤ)
  base : s (slots v).base.val = (a.base : ℤ)

/-- The extra sources in the direct bank. -/
structure Direct (a : Args) (d : View) (s : Memory) : Prop where
  matrix : a.base = d.matrix
  target : s 222 = (d.target : ℤ)
  columns : s 226 = (d.columns : ℤ)
  scale : s 220 = (d.D : ℤ)

/-- A warm image needs exactly one high word to run. The tables themselves
are interpreted in the separate readback theorem. -/
structure Warm (m n : ℕ) (a : Args) (d : View) (s : Memory) : Prop where
  low : 257 ≤ a.base
  room : scaleAt a.base m n < a.F
  scale : s (scaleAt a.base m n) = (d.D : ℤ)
  layout : d = shifted a.base m n d.D

def Source (v : Variant) (m n : ℕ) (a : Args) (d : View) (s : Memory) : Prop :=
  match v with
  | .direct => Direct a d s
  | .left | .right => Warm m n a d s

structure Input (v : Variant) (m n : ℕ) (a : Args) (d : View) (s : Memory) : Prop where
  ports : Ports v m n a s
  source : Source v m n a d s
  high : 265 ≤ a.F

structure Copied (m n : ℕ) (a : Args) (s : Memory) : Prop where
  free : s 113 = (a.F : ℤ)
  rows : s 160 = (m : ℤ)
  cols : s 161 = (n : ℤ)
  wire : s 180 = (a.p : ℤ)
  moves : s 183 = (a.moves : ℤ)
  count : s 184 = (a.K : ℤ)
  split : s 165 = (a.split : ℤ)
  exponent : s 166 = (a.a : ℤ)
  x : s 171 = (a.x : ℤ)
  y : s 172 = (a.y : ℤ)
  b : s 186 = a.b
  q : s 187 = a.q
  cache : s 188 = (a.cache : ℤ)

/-- The same low words at every return, with two copies of the actual D. -/
structure Header (m n : ℕ) (a : Args) (d : View) (s : Memory) : Prop extends Copied m n a s where
  matrix : s 181 = (d.matrix : ℤ)
  target : s 182 = (d.target : ℤ)
  columns : s 162 = (d.columns : ℤ)
  gramScale : s 163 = (d.D : ℤ)
  scoreScale : s 185 = (d.D : ℤ)

def links (v : Variant) : List Transfers.Link :=
  [(r[113],r[212]), (r[160],r[241]), (r[161],r[240]), (r[180],r[239]),
   (r[183],r[224]), (r[184],(slots v).count), (r[165],(slots v).split),
   (r[166],(slots v).exponent), (r[171],r[152]), (r[172],r[153]),
   (r[186],r[154]), (r[187],r[155]), (r[188],(slots v).cache), (r[181],(slots v).base)]

def copyOps (v : Variant) := Transfers.ops (links v)

def directOps : Ops :=
  [.add r[182] r[222] r[20], .add r[162] r[226] r[20],
   .add r[163] r[220] r[20], .add r[185] r[220] r[20]]

/-- 21 holds the rectangle size, 22 includes the target, and 23 first
holds the field count and then the effective address of the load. -/
def pointerOps : Ops :=
  [.mul r[21] r[160] r[161], .add r[22] r[21] r[160], .add r[23] r[22] r[22],
   .add r[181] r[181] r[23], .add r[182] r[181] r[21],
   .add r[162] r[181] r[22], .add r[23] r[162] r[22]]

def loadOps : Ops := [.load r[163] r[23], .add r[185] r[163] r[20]]

def suffix : Variant → Text
  | .direct => block directOps
  | .left | .right => .seq (block pointerOps) (block loadOps)

def text (v : Variant) : Text := .seq (block (copyOps v)) (suffix v)
def code (v : Variant) (pc : ℕ) : Program := TapeRAM.image (text v) pc

def ticks : Variant → ℕ
  | .direct => 19
  | .left | .right => 24

def copyWrites : Finset ℕ := {20,113,160,161,180,183,184,165,166,171,172,186,187,188,181}
def directWrites : Finset ℕ := {182,162,163,185}
def pointerWrites : Finset ℕ := {21,22,23,181,182,162}
def loadWrites : Finset ℕ := {163,185}
def warmWrites := pointerWrites ∪ loadWrites
def writes (v : Variant) : Finset ℕ :=
  copyWrites ∪ match v with
    | .direct => directWrites
    | .left | .right => warmWrites

theorem text_size (v : Variant) : (lowered (text v)).size = ticks v := by cases v <;> rfl
theorem deterministic (v : Variant) : coinFree (lowered (text v)) = true := by cases v <;> rfl
theorem length (v : Variant) (pc : ℕ) : (code v pc).length = ticks v :=
  (LinftySVP.Algorithm.Structured.fragment_length ..).trans (text_size v)

theorem writes_low (v : Variant) {i : ℕ} (hi : i ∈ writes v) : i ≤ 188 := by
  cases v <;> simp only [writes, copyWrites, directWrites, warmWrites, pointerWrites, loadWrites,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi <;> omega

/-- Widths of the source words. In particular the move count and the
exponent contribute their binary lengths, even when the table is huge. -/
def copyWidth (m n : ℕ) (a : Args) :=
  a.F.size + m.size + n.size + a.p.size + a.moves.size + a.K.size +
  a.split.size + a.a.size + a.x.size + a.y.size + bits a.b + bits a.q +
  a.cache.size + a.base.size

def width (m n : ℕ) (a : Args) (d : View) :=
  copyWidth m n a + d.target.size + d.columns.size + d.D.size

def window (m n : ℕ) (a : Args) (d : View) : Window :=
  ⟨258, a.F, width m n a d, by decide⟩

def price (v : Variant) (m n : ℕ) (a : Args) (d : View) (pc : ℕ) :=
  let L := addressBits (max a.F (pc + ticks v))
  (1 + 3*L + (width m n a d + L + 3)^2) * ticks v

#print axioms text
#print axioms code
#print axioms price
#print axioms text_size
#print axioms writes_low

end CVPRelease.ListHeaders
