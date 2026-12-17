import ExactCVP.ReleaseFreshHead
import ExactCVP.ReleaseCacheLeaf
import ExactCVP.ReleaseShearMatrixRAM
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTransfers

/-!
# A shared reverse chart for an auxiliary rank

The old packed integers end at or before F. The square starts at F,
the diagonal follows the square and the rational rows start at the end
of the diagonal. Both the tagged source and the lift have length zero.
The text contains no parameters, including no cache or matrix values.
-/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

/-- The last two fields in the materializer ABI point to the diagonal
and its end. Register 210 starts the call with d = 0. -/
def setupOps : Ops :=
  [.const r[210] 0, .add r[211] r[153] r[210], .const r[212] 1,
   .add r[212] r[102] r[212], .add r[213] r[113] r[210],
   .add r[214] r[113] r[210], .mul r[215] r[153] r[153],
   .add r[215] r[113] r[215], .add r[216] r[215] r[153]]

/-- Retain 214 from the actual matrix call. Its empty lift at 216
becomes the row destination, and the input targets follow c*n words. -/
def linkOps : Ops :=
  [.add r[211] r[156] r[210], .add r[212] r[155] r[210],
   .add r[215] r[216] r[210], .add r[210] r[153] r[210],
   .mul r[213] r[211] r[210], .add r[213] r[212] r[213]]

/-- The batch cursor already points past the last denominator on exit. -/
def publishOps : Ops := [.add r[155] r[215] r[83], .add r[113] r[81] r[83]]

def text : Text :=
  .seq (block setupOps) (.seq ShearMatrixRAM.text
    (.seq (block linkOps) (.seq batchText (block publishOps))))

def image (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 221 := rfl

theorem image_length (pc : ℕ) : (image pc).length = 221 := by
  rw [image, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem placement {P : Program} {pc : ℕ} (h : At P pc (image pc)) :
    At P pc (fragment ctl (lowered (block setupOps)) pc) ∧
    At P (pc+9) (ShearMatrixRAM.code (pc+9)) ∧
    At P (pc+82) (fragment ctl (lowered (block linkOps)) (pc+82)) ∧
    At P (pc+88) (fragment ctl (lowered batchText) (pc+88)) ∧
    At P (pc+219) (fragment ctl (lowered (block publishOps)) (pc+219)) :=
  ⟨h.first, h.second.first, h.second.second.first,
    h.second.second.second.first, h.second.second.second.second⟩

def dst (n F : ℕ) := F+n*n+n
def next (n c F : ℕ) := dst n F + c*rowLen n
def increment (n c : ℕ) := n*n+n+c*(2+2*n)

theorem next_eq (n c F : ℕ) : next n c F = F + increment n c := by
  simp only [next, dst, increment, rowLen, Nat.add_assoc]

/-- This description is used only under d = 0. The tape has no indices. -/
def request (d r J F : ℕ) : ShearMatrixRAM.Request :=
  let n := 15*d+r
  ⟨d,r,J,F,F,F+n*n,dst n F,fun _ => false⟩

def ptr (n c src F : ℕ) : ShearRAM.Pointers := ⟨src,src+c*n,F,dst n F⟩

/-- A single window for both library calls and all three register blocks. -/
def window (n c J F w : ℕ) : Window :=
  ⟨258,next n c F,J+16+ShearRAM.width n w,by decide⟩

def ticks (n c J w : ℕ) :=
  9 + (ShearMatrixRAM.budget n J + (6 + (batchTicks n w c + 2)))

def fee (n c J F w pc : ℕ) :=
  (window n c J F w).unit (pc+221) * ticks n c J w

def publishWrites : Finset ℕ := {155,113}

def writes (d r c J F : ℕ) : Finset ℕ :=
  let n := 15*d+r
  rg 210 7 ∪ (ShearMatrixRAM.writes (request d r J F) ∪
    (rg 210 6 ∪ (batchWrites (dst n F) n c ∪ publishWrites)))

variable {n d r m c j J src F w i : ℕ} {u v : Memory}

/-- Read only these integer words. No previous pivots, denominator,
suffix rows or original target buffer are assumed to be resident. -/
structure Packed (C : LevelReuse.Cache n) (hk : c ≤ n) (src F : ℕ) (u : Memory) : Prop where
  high : 257 < src
  room : src+c*n+c ≤ F
  lines : WordsAt u src (zm (ShearRAM.cacheLines C hk))
  targets : WordsAt u (src+c*n) (vw (ShearRAM.cacheTargets C hk))

structure Input (C : LevelReuse.Cache n) (hk : c ≤ n) (j src F : ℕ) (u : Memory) : Prop
    extends Packed C hk src F u where
  level : u 102 = j
  free : u 113 = F
  rank : u 153 = n
  base : u 155 = src
  cut : u 156 = c

theorem Packed.front {C : LevelReuse.Cache n} {hk : c ≤ n} (h : Packed C hk src F u) :
    257 < F := by
  have := h.high
  have := h.room
  omega

theorem unique_map (hd : d = 0) (M N : Maps (15*d) r) : M = N := by
  funext a
  have := a.isLt
  omega

theorem area_zero (hd : d = 0) : (request d r J F).area = 0 := by
  simp [request, ShearMatrixRAM.Request.area, ShearMatrixRAM.Request.rows, hd]

theorem mem_writes (hd : d = 0) :
    i ∈ writes d r c J F ↔
      (20 ≤ i ∧ i < 84) ∨ i = 113 ∨ i = 155 ∨ (210 ≤ i ∧ i ≤ 216) ∨ i = 256 ∨
      (F ≤ i ∧ i < next (15*d+r) c F) := by
  simp only [writes, Finset.mem_union, mem_rg, ShearMatrixRAM.writes,
    ShearMatrixRAM.buffers, ShearMatrixRAM.mem_scratch, area_zero hd, batchWrites,
    ShearRAM.mem_footprint, publishWrites, Finset.mem_insert, Finset.mem_singleton]
  simp only [ShearMatrixRAM.Request.cells, ShearMatrixRAM.Request.n,
    ShearMatrixRAM.Request.rows, request, next, dst]
  omega

/-- This stronger register frame includes the caller banks on either side
of the forest arguments, and the single high cell 257. -/
structure Frame (n c F : ℕ) (u v : Memory) : Prop where
  regs : ∀ i, 84 ≤ i → i < 210 → i ≠ 113 → i ≠ 155 → v i = u i
  old : ∀ i, 257 ≤ i → i < F → v i = u i
  tail : ∀ i, next n c F ≤ i → v i = u i

theorem frame (hd : d = 0) (high : 257 < F) (fr : SameOutside (writes d r c J F) u v) :
    Frame (15*d+r) c F u v := by
  have grow : F ≤ next (15*d+r) c F := by rw [next_eq]; exact Nat.le_add_right ..
  constructor
  · intro a lo hi ne nf
    exact fr _ (by rw [mem_writes hd]; omega)
  · intro a lo hi
    exact fr _ (by rw [mem_writes hd]; omega)
  · intro a lo
    exact fr _ (by rw [mem_writes hd]; omega)

theorem Frame.clean (h : Frame n c F u v) (fresh : Guest.Clean F u) :
    Guest.Clean (next n c F) v := by
  intro a ha
  rw [h.tail a ha]
  exact fresh a (le_trans (by rw [next_eq]; exact Nat.le_add_right ..) ha)

theorem Frame.words {p : ℕ} {xs : List ℤ} (h : Frame n c F u v)
    (high : 256 < p) (room : p + xs.length ≤ F) (data : WordsAt u p xs) :
    WordsAt v p xs := by
  intro k
  have := k.isLt
  exact (h.old _ (by omega) (by omega)).trans (data k)

#print axioms text
#print axioms image
#print axioms request
#print axioms placement
#print axioms mem_writes
#print axioms Frame.clean

end CVPRelease.AuxRows
