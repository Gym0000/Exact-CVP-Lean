import ExactCVP.ReleaseShearMatrixRAM
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseLayerInit

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

/-- The four natural inputs. No random or derived data are parameters of the text. -/
structure Params where
  d : ℕ
  m : ℕ
  j : ℕ
  p : ℕ

namespace Params
variable (a : Params)

abbrev rows := 15*a.d
abbrev n := a.rows+a.m
abbrev area := a.rows*a.m
abbrev cells := a.n*a.n
abbrev Tape := Front.Bits a.area
abbrev Matrix := Maps a.rows a.m
def square := a.p+a.area
def diag := a.square+a.cells
def raw := a.diag+a.n
def next := a.raw+a.area

def window : Window := ⟨258,a.next,a.j+1+16,by decide⟩
def request (t : a.Tape) := ShearMatrixRAM.packed a.d a.m (a.j+1) a.p t

theorem next_eq : a.next = a.p+2*a.area+a.cells+a.n := by
  unfold next raw diag square
  omega

theorem top : a.p+a.area ≤ a.window.hi := by
  change _ ≤ a.next
  rw [next_eq]
  omega

theorem layout (high : 257 < a.p) (t : a.Tape) :
    ShearMatrixRAM.Layout (a.request t) a.window := by
  have eq : ShearMatrixRAM.window (a.request t) = a.window := by
    unfold ShearMatrixRAM.window window request
    rw [ShearMatrixRAM.packed_limit,next_eq]
    rfl
  rw [← eq]
  exact ShearMatrixRAM.packed_layout _ _ _ _ _ (by omega)

end Params

structure Input (a : Params) (v : Memory) : Prop where
  dim : v 100 = a.d
  cols : v 101 = a.m
  level : v 102 = a.j
  free : v 113 = a.p

/-- These five registers survive both subroutines. 117 through 119 also
survive layer initialization and its scan. -/
structure Pointers (a : Params) (v : Memory) : Prop where
  matrix : v 105 = a.raw
  free : v 113 = a.next
  tape : v 117 = a.p
  shear : v 118 = a.square
  diagonal : v 119 = a.diag

def shapeOps : Ops :=
  [.const r[20] 0, .const r[21] 1, .const r[22] 15, .mul r[22] r[22] r[100],
   .mul r[201] r[22] r[101], .add r[23] r[22] r[101], .mul r[24] r[23] r[23],
   .add r[200] r[113] r[20]]

def argOps : Ops :=
  [.add r[210] r[100] r[20], .add r[211] r[101] r[20], .add r[212] r[102] r[21],
   .add r[213] r[200] r[20], .add r[214] r[200] r[201], .add r[215] r[214] r[24],
   .add r[216] r[215] r[23]]

def saveOps : Ops :=
  [.add r[105] r[216] r[20], .add r[113] r[216] r[201], .add r[117] r[213] r[20],
   .add r[118] r[214] r[20], .add r[119] r[215] r[20]]

def setup : Text := .seq (block shapeOps) (.seq (block argOps) (block saveOps))
def body : Text := .seq TapeRAM.tapeText ShearMatrixRAM.text
def text : Text := .seq setup body
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem setup_clean : coinFree (lowered setup) = true := rfl
theorem setup_size : (lowered setup).size = 20 := rfl
theorem text_size : (lowered text).size = 108 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 108 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length,text_size]

def shapeRegs : Finset ℕ := {20,21,22,23,24,200,201}
def argRegs := rg 210 7
def saveRegs : Finset ℕ := {105,113,117,118,119}
def setupRegs := shapeRegs ∪ (argRegs ∪ saveRegs)
def shearWrites (a : Params) :=
  ShearMatrixRAM.scratch ∪ (rg a.square a.cells ∪ rg a.diag a.n ∪ rg a.raw a.area)
def bodyWrites (a : Params) := TapeRAM.tapeWrites a.p a.area ∪ shearWrites a
def writes (a : Params) := setupRegs ∪ bodyWrites a

/-- All branches use the same physical duration. -/
def shearTicks (a : Params) :=
  6 + (6 + (4 + ((a.j+13)/15*5 + 3))) +
    (ShearMatrixRAM.scanTicks a.cells 3 + (ShearMatrixRAM.scanTicks a.n 15 +
      ShearMatrixRAM.scanTicks a.area 11))
def ticks (a : Params) := 20 + (TapeRAM.tapeTicks a.area + shearTicks a)

theorem shear_ticks (a : Params) (t : a.Tape) :
    ShearMatrixRAM.ticks (a.request t) = shearTicks a := rfl

theorem ticks_eq (a : Params) :
    ticks a = 7*a.cells + 19*a.n + 23*a.area + 5*((a.j+13)/15) + 59 := by
  unfold ticks
  rw [TapeRAM.tape_ticks,← shear_ticks a (fun _ => false),ShearMatrixRAM.ticks_eq]
  change 20 + (8*a.area+8 + (7*a.cells+19*a.n+15*a.area+5*((a.j+13)/15)+31)) = _
  omega

theorem mem_setup {q : ℕ} : q ∈ setupRegs ↔
    (20 ≤ q ∧ q ≤ 24) ∨ q = 200 ∨ q = 201 ∨ (210 ≤ q ∧ q ≤ 216) ∨
      q = 105 ∨ q = 113 ∨ (117 ≤ q ∧ q ≤ 119) := by
  simp only [setupRegs,shapeRegs,argRegs,saveRegs,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,mem_rg]
  omega

theorem mem_writes {a : Params} {q : ℕ} : q ∈ writes a ↔
    (20 ≤ q ∧ q < 40) ∨ q = 105 ∨ q = 113 ∨ (117 ≤ q ∧ q ≤ 119) ∨ q = 200 ∨ q = 201 ∨
    q = 206 ∨ q = 208 ∨ (210 ≤ q ∧ q ≤ 216) ∨ q = 256 ∨ (a.p ≤ q ∧ q < a.next) := by
  simp only [writes,mem_setup,bodyWrites,TapeRAM.tapeWrites,TapeRAM.descriptors,
    TapeRAM.writerRegs,shearWrites,ShearMatrixRAM.mem_scratch,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,mem_rg,Params.next,Params.raw,Params.diag,Params.square]
  omega

def Kept (a : Params) (v u : Memory) : Prop :=
  (∀ q, 100 ≤ q → q ≤ 104 → u q = v q) ∧ u 116 = v 116 ∧
  (∀ q, 256 < q → q < a.p → u q = v q) ∧ ∀ q, a.next ≤ q → u q = v q

theorem keep {a : Params} {v u : Memory} (high : 257 < a.p)
    (fr : SameOutside (writes a) v u) : Kept a v u := by
  have := a.next_eq
  refine ⟨fun q l h => fr q ?_,fr _ ?_,fun q l h => fr q ?_,fun q h => fr q ?_⟩
  all_goals rw [mem_writes]; omega

end CVPRelease.MatrixDraw
