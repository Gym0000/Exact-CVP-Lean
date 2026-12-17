import ExactCVP.ReleaseRootPass
import ExactCVP.ReleaseForestBound
import ExactCVP.ReleasePackRows

/-!
# Forward materialization of a chronological hit buffer

All operands come from the register bank or a resident array. The two
countdowns are converted to forward offsets before decrementing. There
is no loop over the size of the input table or the root quota.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.IntegerAveraging Chronology

def initOps : Ops :=
  [.const r[20] 1, .const r[21] 2, .const r[22] 3, .mul r[23] r[212] r[20]]

/-- The old countdown determines the zero-based hit number and triple pointer. -/
def locateOps : Ops :=
  [.sub r[24] r[212] r[23], .sub r[23] r[23] r[20],
   .mul r[25] r[22] r[24], .add r[25] r[215] r[25]]

def fetchOps : Ops :=
  [.load r[26] r[25], .add r[25] r[25] r[20], .load r[27] r[25],
   .add r[25] r[25] r[20], .load r[28] r[25]]

/-- Only the trigger selects a route. Its two partners select the row operands. -/
def routeOps : Ops :=
  [.add r[26] r[214] r[26], .load r[26] r[26], .ediv r[26] r[26] r[216],
   .add r[29] r[218] r[24], .store r[29] r[26]]

def baseOps : Ops :=
  [.mul r[27] r[27] r[211], .add r[27] r[213] r[27],
   .mul r[28] r[28] r[211], .add r[28] r[213] r[28],
   .mul r[29] r[24] r[211], .add r[29] r[217] r[29], .mul r[30] r[211] r[20]]

def columnOps : Ops :=
  [.sub r[31] r[211] r[30], .sub r[30] r[30] r[20],
   .add r[32] r[27] r[31], .add r[33] r[28] r[31], .add r[31] r[29] r[31]]

/-- Signed Euclidean division, including on negative odd sums. -/
def averageOps : Ops :=
  [.load r[32] r[32], .load r[33] r[33], .add r[32] r[32] r[33],
   .ediv r[32] r[32] r[21], .store r[31] r[32]]

def column : Text := .seq (block columnOps) (block averageOps)
def row : Text := .whilePos r[30] column
def body : Text :=
  .seq (block locateOps) (.seq (block fetchOps)
    (.seq (block routeOps) (.seq (block baseOps) row)))

/-- Fixed returning RAM text, with no Lean data parameters. -/
def emitPairs : Text := .seq (block initOps) (.whilePos r[23] body)
def program (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered emitPairs) pc

theorem emitPairs_clean : coinFree (lowered emitPairs) = true := rfl
theorem emitPairs_size : (lowered emitPairs).size = 45 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 45 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, emitPairs_size]

def rowTicks (n : ℕ) := n * (5 + 5 + 3) + 3
def bodyTicks (n : ℕ) := 4 + (5 + (5 + (7 + rowTicks n)))
def ticks (n h : ℕ) := 4 + (h * (bodyTicks n + 3) + 3)

theorem rate (n h : ℕ) :
    ticks n h = 7 + h * (27 + 13*n) ∧ ticks n h ≤ 27 * ((n+1)*h+1) := by
  unfold ticks bodyTicks rowTicks
  constructor
  · ring
  · nlinarith [Nat.zero_le (n*h)]

variable {u n h : ℕ}

/-- The two results at a single record, before flattening the output arrays. -/
def pair (X : Fin u → Vec n) (t : Hit u) : Vec n := midpoint (X t.2.1) (X t.2.2)
def route (R : Fin u → ℕ) (D : ℕ) (t : Hit u) : ℕ := R t.1 / D

def rows (X : Fin u → Vec n) (hs : List (Hit u)) : Fin hs.length → Vec n :=
  fun i => pair X (hs.get i)
def routes (R : Fin u → ℕ) (D : ℕ) (hs : List (Hit u)) : Fin hs.length → ℕ :=
  fun i => route R D (hs.get i)

theorem rows_order (X : Fin u → Vec n) (hs : List (Hit u)) :
    List.ofFn (rows X hs) = hs.map (pair X) := by
  rw [← List.ofFn_get hs, List.map_ofFn, List.ofFn_get]
  rfl

theorem routes_order (R : Fin u → ℕ) (D : ℕ) (hs : List (Hit u)) :
    List.ofFn (routes R D hs) = hs.map (route R D) := by
  rw [← List.ofFn_get hs, List.map_ofFn, List.ofFn_get]
  rfl

/-- Valid forward index when the remaining count is k+1. -/
def forward (k : Fin h) : Fin h := ⟨h - (k.val+1), by omega⟩

theorem offset (k : Fin h) : (h : ℤ) - ((k.val+1 : ℕ) : ℤ) = ((forward k).val : ℤ) := by
  unfold forward
  simp only
  omega

/-- The five bases may be supplied in any physical order. -/
structure Bases where
  x : ℕ
  r : ℕ
  hits : ℕ
  outX : ℕ
  outR : ℕ

def sources (p : Bases) (u n h : ℕ) :=
  rg p.x (u*n) ∪ rg p.r u ∪ rg p.hits (3*h)

def outputs (p : Bases) (n h : ℕ) := rg p.outX (h*n) ∪ rg p.outR h

def regs := rg 20 14 ∪ ({256} : Finset ℕ)
def writes (p : Bases) (n h : ℕ) := regs ∪ outputs p n h

/-- Only output cells must be exclusive. Read-only arrays can alias. -/
structure Layout (W : Window) (p : Bases) (u n h : ℕ) : Prop where
  xHigh : 256 < p.x
  rHigh : 256 < p.r
  hitsHigh : 256 < p.hits
  outXHigh : 256 < p.outX
  outRHigh : 256 < p.outR
  xEnd : p.x + u*n ≤ W.hi
  rEnd : p.r + u ≤ W.hi
  hitsEnd : p.hits + 3*h ≤ W.hi
  outXEnd : p.outX + h*n ≤ W.hi
  outREnd : p.outR + h ≤ W.hi
  separate : Disjoint (sources p u n h) (outputs p n h)
  dest : Disjoint (rg p.outX (h*n)) (rg p.outR h)

structure Args (p : Bases) (u n h D : ℕ) (m : LinftySVP.Algorithm.Memory) : Prop where
  size : m 210 = (u : ℤ)
  dim : m 211 = (n : ℤ)
  count : m 212 = (h : ℤ)
  x : m 213 = (p.x : ℤ)
  r : m 214 = (p.r : ℤ)
  hits : m 215 = (p.hits : ℤ)
  divisor : m 216 = (D : ℤ)
  outX : m 217 = (p.outX : ℤ)
  outR : m 218 = (p.outR : ℤ)

structure Input (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D : ℕ) (m : LinftySVP.Algorithm.Memory) : Prop where
  args : Args p u n hs.length D m
  table : Edge.TableAt m p.x X
  paths : ∀ i : Fin u, m (p.r+i.val) = (R i : ℤ)
  triples : WordsAt m p.hits (Middle.words hs)

/-- Separate bounds for signed coordinates and the unsigned route words.
The divisor may be wider than either kind of data. -/
structure Widths (w b : ℕ) (X : Fin u → Vec n) (R : Fin u → ℕ) : Prop where
  coeff : Edge.FitsTable w X
  path : ∀ i, (R i).size ≤ b

def payload (w b D : ℕ) : ℕ := max w (max b (ScalarBounds.bits D))

theorem payload_eq (w b D : ℕ) : payload w b D = max w (max b D.size) := by
  rw [payload, ScalarBounds.bits_eq_size]

theorem Widths.edge {w b : ℕ} {X : Fin u → Vec n} {R : Fin u → ℕ}
    (fit : Widths w b X R) (t : Hit u) : ForestBound.PairFits w (X t.2.1) (X t.2.2) :=
  ForestBound.pairFits (ForestBound.fits_iff_size.mpr (fit.coeff _))
    (ForestBound.fits_iff_size.mpr (fit.coeff _))

#print axioms emitPairs
#print axioms program
#print axioms ticks
#print axioms pair
#print axioms route
#print axioms rows
#print axioms routes
#print axioms payload

end CVPRelease.EmitPairs
