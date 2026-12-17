import ExactCVP.ReleaseEndLeaf
import ExactCVP.ReleaseTraverse

/-! Fixed program and the layout of the reusable working area. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}

/-- The caller provides the count in 100 and the usual fresh-leaf descriptors.
Register 101 counts down. Register 102 remembers the original output base.
The two copies of the tape base in the leaf ABI share a single backup. -/
def saveOps : Ops :=
  [.const r[103] 1, .mul r[101] r[100] r[103], .mul r[102] r[219] r[103],
   .mul r[104] r[200] r[103], .mul r[105] r[201] r[103],
   .mul r[106] r[210] r[103], .mul r[107] r[211] r[103], .mul r[108] r[212] r[103],
   .mul r[109] r[249] r[103], .mul r[110] r[251] r[103]]

/-- Rebuild the overwritten descriptors, bump the physical pointer by the
rank (even on the last pass), then decrement the counter. -/
def nextOps : Ops :=
  [.mul r[200] r[104] r[103], .mul r[201] r[105] r[103],
   .mul r[210] r[106] r[103], .mul r[211] r[107] r[103],
   .mul r[212] r[108] r[103], .mul r[213] r[104] r[103], .const r[214] 0,
   .mul r[249] r[109] r[103], .mul r[251] r[110] r[103],
   .add r[219] r[219] r[248], .sub r[101] r[101] r[103]]

def body : Text := .seq freshText (block nextOps)
def loopText : Text := .whilePos r[101] body
def text : Text := .seq (block saveOps) loopText

/-- A downstream consumer. Its only entry registers are count, rank and
the original base. It streams every signed word into register 114. -/
def beginOps : Ops :=
  [.const r[111] 1, .mul r[112] r[100] r[248], .mul r[113] r[102] r[111]]
def fetchOps : Ops :=
  [.load r[114] r[113], .add r[113] r[113] r[111], .sub r[112] r[112] r[111]]
def scanText : Text := .seq (block beginOps) (.whilePos r[112] (block fetchOps))
def fullText : Text := .seq text scanText

theorem save_size : (lowered (block saveOps)).size = 10 := rfl
theorem next_size : (lowered (block nextOps)).size = 11 := rfl
theorem body_size : (lowered body).size = 550 := rfl
theorem loop_size : (lowered loopText).size = 555 := rfl
theorem text_size : (lowered text).size = 565 := rfl
theorem scan_size : (lowered scanText).size = 11 := rfl
theorem full_size : (lowered fullText).size = 576 := rfl

/-- The job indexes certificates only. Neither the instruction list nor
the control transfers are specialized to any of these fields. -/
structure Job (d r D c : ℕ) where
  q : Request d r D c
  a : Bases
  p : ℕ
  dst : ℕ
  k : ℕ
  H : ℕ
  Y : ℕ
  pc : ℕ

def packed (q : Request d r D c) (k H Y pc : ℕ) : Job d r D c :=
  ⟨q,EndLeaf.packed q.base,EndLeaf.matrixBase q.base,EndLeaf.destBase q.base,k,H,Y,pc⟩

namespace Job
variable (J : Job d r D c)

def ptr (i : ℕ) := J.dst + i * (15*d+r)
def stop := J.ptr J.k
def limit := J.pc + 576
def site := J.pc + 13
def W : Window :=
  ⟨258, max J.stop (max J.k (max (15*d+r) (J.q.base.leaf.p+2))),
    EndLeaf.resultBits J.q.base J.H J.Y, Nat.le_refl _⟩

theorem ptr_zero : J.ptr 0 = J.dst := by simp [ptr]
theorem ptr_next (i : ℕ) : J.ptr (i+1) = J.ptr i + (15*d+r) := by
  rw [ptr, ptr, Nat.succ_mul, Nat.add_assoc]

/-- Every live array ends before the first output. This permits the
destination to advance by an arbitrary number of whole records. -/
structure Layout : Prop where
  first : FreshLayout J.q J.a J.p J.dst
  sums : J.a.sums + J.q.xs.length ≤ J.dst
  records : J.a.table + J.q.xs.length * (15*d+r-c) ≤ J.dst
  rows : J.a.rows + c * (2+2*(15*d+r)) ≤ J.dst
  pairs : J.a.qs + 2*c ≤ J.dst
  tape : J.a.src + J.q.reader.count ≤ J.dst
  matrix : J.p + (15*d+r)*(15*d+r) ≤ J.dst
  tmp : J.a.vec + (15*d+r) ≤ J.dst

structure Valid : Prop where
  layout : J.Layout
  positive : 0 < J.q.Q
  original : 0 < J.q.nOrig
  small : J.q.base.leaf.Small J.Y
  fields : PickRow.Chart J.q.base.leaf J.H

structure Input (m : Memory) : Prop where
  count : m 100 = (J.k : ℤ)
  leaf : FreshInput J.q J.a J.p J.dst m

end Job

variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

theorem packed_layout (q : Request d r D c) (k H Y pc : ℕ) :
    (packed q k H Y pc).Layout := by
  refine ⟨EndLeaf.packed_fresh_layout q,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [packed,EndLeaf.destBase,EndLeaf.matrixBase,EndLeaf.packed,PickRow.packed,
      q.length,show q.base.xs = q.xs from rfl]
    omega

theorem Job.Layout.high (b : J.Layout) : 256 < J.dst := b.first.output.vecHigh

theorem Job.Layout.at_ptr (b : J.Layout) (i : ℕ) :
    FreshLayout J.q J.a J.p (J.ptr i) := by
  have h : J.dst ≤ J.ptr i := Nat.le_add_right ..
  have out := b.first.output
  have sep {l n : ℕ} (endAt : l+n ≤ J.dst) :
      Disjoint (rg (J.ptr i) (15*d+r)) (rg l n) :=
    apart_disjoint (.inr (endAt.trans h))
  have tape := b.tape
  rw [← J.q.length] at tape
  exact ⟨⟨b.first.reader,⟨out.sumsHigh,out.tableHigh,out.srcHigh,b.high.trans_le h,
    out.rowsHigh,out.qsHigh,sep b.sums,sep b.records,sep tape,sep b.rows,sep b.pairs⟩,
    b.first.matrixHigh,b.first.matrixTmp,sep b.matrix,(sep b.tmp).symm⟩,
    b.first.sums,b.first.records,b.first.rows,b.first.pairs,b.first.matrix⟩

theorem Job.ptr_le (J : Job d r D c) (h : i ≤ J.k) : J.ptr i ≤ J.stop :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem Job.room (J : Job d r D c) :
    J.stop ≤ J.W.hi ∧ J.k ≤ J.W.hi ∧ 15*d+r ≤ J.W.hi ∧ J.q.base.leaf.p+2 ≤ J.W.hi := by
  simp only [W]
  omega

theorem Job.Layout.room (b : J.Layout) : 256 < J.W.hi :=
  b.high.trans_le ((Nat.le_add_right ..).trans J.room.1)

#print axioms text
#print axioms fullText
#print axioms packed_layout
#print axioms Job.Layout.at_ptr

end CVPRelease.LeafBatch
