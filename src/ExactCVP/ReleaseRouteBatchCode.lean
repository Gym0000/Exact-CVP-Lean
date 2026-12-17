import ExactCVP.ReleaseRouteTape
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleasePeelRAM

/-! # Batch layout and physical text

The input carries only the original rows, the shear, their addresses and
the scalar parameters. The tape, paths and mark pointers occupy successive
intervals. All three intervals can be empty at once.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

/-- Logical interpretation of the entry registers and resident arrays. -/
structure Batch where
  d : ℕ
  m : ℕ
  j : ℕ
  u : ℕ
  X : Fin u → Vec (15*d+m)
  M : Maps (15*d) m
  src : ℕ
  mat : ℕ
  p : ℕ
  B : ℕ

namespace Batch
variable (a : Batch)

abbrev n := 15*a.d+a.m
abbrev l := Front.groupBits a.j
abbrev N := Front.groups a.j
def stride := Front.recordBits 0 a.l a.j
def len := a.stride*a.u
def paths := a.p+a.len
def marks := a.paths+a.u
def free := a.marks+a.u
abbrev Tape := Front.Bits a.len
def window := RouteTape.listWindow a.p a.paths a.marks 0 a.l a.j a.u

theorem stride_eq : a.stride = (a.j+1)*(a.l+1) := by
  rw [stride, Front.recordBits_eq, Nat.zero_add]

theorem free_eq : a.free = a.p + ((a.j+1)*(2*(a.j+1)+1)+2)*a.u := by
  rw [free, marks, paths, len, stride_eq, l, Front.groupBits]
  ring

theorem top : a.window.hi = max a.stride a.free := by
  change max (max a.stride a.paths) (max a.marks a.free) = _
  unfold free marks
  omega

theorem free_le : a.free ≤ a.window.hi := by rw [top]; exact le_max_right ..

theorem power_width : a.l+1 ≤ (a.window.env 0).width := by
  have h : a.l+1 ≤ (a.j+1)*(a.l+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact h.trans (RouteTape.list_room (q := a.p) (d := a.paths) (e := a.marks)
    (u := a.u) (B := 0)).wide

end Batch

structure Valid (a : Batch) : Prop where
  high : 258 ≤ a.p
  srcHigh : 256 < a.src
  matHigh : 256 < a.mat
  srcEnd : a.src+a.u*a.n ≤ a.p
  matEnd : a.mat+15*a.d*a.m ≤ a.p

structure Input (a : Batch) (s : Mem) : Prop where
  dim : s 100 = a.d
  cols : s 101 = a.m
  level : s 102 = a.j
  rows : s 103 = a.u
  src : s 104 = a.src
  mat : s 105 = a.mat
  free : s 113 = a.p
  quota : s 116 = a.B
  coeff : Edge.TableAt s a.src a.X
  matrix : ∀ (i : Fin (15*a.d)) (k : Fin a.m), s (a.mat+i.val*a.m+k.val) = (a.M i k).val

variable {a : Batch}

theorem Valid.layout (h : Valid a) :
    RouteTape.Layout a.p a.paths a.marks a.stride a.u := by
  have := h.high
  constructor
  · omega
  all_goals try apply Finset.disjoint_left.mpr
  all_goals simp only [RouteTape.outputs, Finset.mem_union, mem_rg, Batch.marks,
    Batch.paths, Batch.len]
  all_goals omega

theorem Valid.room (h : Valid a) : 256 < a.window.hi := by
  have hi := h.high
  have top := a.free_le
  unfold Batch.free Batch.marks Batch.paths at top
  omega

/-- Slots 202 through 204 already have their decoder values during the draw.
The doubling loop consumes only its own copy of the exponent in 20. -/
def shapeOps : Ops :=
  [.const r[22] 1, .add r[23] r[102] r[22], .add r[202] r[23] r[23],
   .mul r[20] r[202] r[22], .mul r[203] r[102] r[22], .mul r[204] r[103] r[22]]

def lengthOps : Ops :=
  [.const r[22] 1, .mul r[114] r[21] r[22], .mul r[200] r[113] r[22],
   .add r[24] r[202] r[22], .mul r[24] r[23] r[24], .mul r[201] r[24] r[204]]

def setup : Text := .seq (block shapeOps) (.seq Setup.powText (block lengthOps))

/-- Use the actual end of the tape in 208. Publish the path base and the
first unused word before entering the decoder, which preserves them. -/
def linkOps : Ops :=
  [.const r[201] 0, .add r[205] r[208] r[201], .add r[106] r[208] r[201],
   .add r[206] r[205] r[204], .add r[113] r[206] r[204]]

def decode : Text := .seq (block linkOps) RouteTape.listText
def program : Text := .seq (.seq setup TapeRAM.tapeText) decode
def code (pc : ℕ) := TapeRAM.image program pc
def online : Text := .seq program PeelRAM.program
def onlineCode (pc : ℕ) := TapeRAM.image online pc

def setupTicks (a : Batch) := 6 + (1 + (a.l*(3+3)+3) + 6)
def decodeTicks (a : Batch) := 5 + RouteTape.listTicks a.l a.j a.u
def ticks (a : Batch) := setupTicks a + TapeRAM.tapeTicks a.len + decodeTicks a

def setupRegs : Finset ℕ := {20,21,22,23,24,114,200,201,202,203,204,256}
def linkRegs : Finset ℕ := {106,113,201,205,206}
def decodeWrites (a : Batch) := linkRegs ∪ RouteTape.listWrites a.paths a.marks a.u
def writes (a : Batch) :=
  setupRegs ∪ TapeRAM.tapeWrites a.p a.len ∪ decodeWrites a

theorem setup_size : (lowered setup).size = 21 := rfl
theorem decode_size : (lowered decode).size = 52 := rfl
theorem size : (lowered program).size = 88 := rfl
theorem online_size : (lowered online).size = 1032 := rfl
theorem setup_clean : coinFree (lowered setup) = true := rfl
theorem decode_clean : coinFree (lowered decode) = true := rfl
theorem length (pc : ℕ) : (code pc).length = 88 := rfl

#print axioms setup
#print axioms decode
#print axioms program
#print axioms code
#print axioms online
#print axioms onlineCode
#print axioms Batch.stride_eq
#print axioms Batch.top
#print axioms Batch.free_le
#print axioms Batch.power_width
#print axioms Valid.room
#print axioms setup_size
#print axioms decode_size
#print axioms size
#print axioms online_size
#print axioms setup_clean
#print axioms decode_clean
#print axioms length
#print axioms Batch.free_eq
#print axioms Valid.layout

end CVPRelease.RouteBatch
