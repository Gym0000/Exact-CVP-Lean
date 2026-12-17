import ExactCVP.ReleasePivotUsePlaced

/-!
# Right multiplication on a resident signed rectangle and square
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open ScoreRAM (tailSum tail_bits tail_start tail_end tail_step)

/-- q points to the rectangle, p to the change matrix and d to the product.
The input matrices for this standalone routine can overlap each other. -/
structure MulLayout (W : Window) (q p d m n : ℕ) : Prop where
  output : Space W d m n
  leftHigh : 257 < q
  leftRoom : q+m*n ≤ W.hi
  rightHigh : 257 < p
  rightRoom : p+n*n ≤ W.hi
  sepLeft : apart q (m*n) d (m*n)
  sepRight : apart p (n*n) d (m*n)

structure MulHeader (q p d m n : ℕ) (s : Mem) : Prop where
  dim : s 200 = n
  right : s 202 = p
  rows : s 203 = m
  left : s 204 = q
  dst : s 205 = d

def productWidth (n w b : ℕ) := w + b + n.size

variable {W : Window} {p q d m n w b : ℕ} {s u : Mem}
    {X : Matrix (Fin m) (Fin n) ℤ} {C : Matrix (Fin n) (Fin n) ℤ}

structure Factors (q p d : ℕ) (X : Matrix (Fin m) (Fin n) ℤ)
    (C : Matrix (Fin n) (Fin n) ℤ) (s : Mem) : Prop where
  header : MulHeader q p d m n s
  left : TableAt s q X
  right : Stored s p C

theorem Factors.keep (h : Factors q p d X C s) (lay : MulLayout W q p d m n)
    (fr : SameOutside (area d m n) s u) : Factors q p d X C u := by
  have keep (x : ℕ) (lo : 99 < x) (hi : x < 256) := fr x (Grid.outside lay.output lo hi)
  refine ⟨⟨(keep 200 (by decide) (by decide)).trans h.header.dim,
    (keep 202 (by decide) (by decide)).trans h.header.right,
    (keep 203 (by decide) (by decide)).trans h.header.rows,
    (keep 204 (by decide) (by decide)).trans h.header.left,
    (keep 205 (by decide) (by decide)).trans h.header.dst⟩, ?_, ?_⟩
  · exact keep_table (A := X) h.left lay.leftHigh lay.sepLeft fr
  · exact keep_table (A := C) h.right lay.rightHigh lay.sepRight fr

namespace Dot

def init : Ops := [.const ⟨80,by decide⟩ 0, .add ⟨81,by decide⟩ ⟨200,by decide⟩ ⟨80,by decide⟩]
def dec : Ops := [.sub ⟨81,by decide⟩ ⟨81,by decide⟩ ⟨79,by decide⟩]
def loadLeft : Ops :=
  fetch ⟨91,by decide⟩ ⟨204,by decide⟩ ⟨200,by decide⟩ ⟨76,by decide⟩ ⟨81,by decide⟩
def loadRight : Ops :=
  fetch ⟨92,by decide⟩ ⟨202,by decide⟩ ⟨200,by decide⟩ ⟨81,by decide⟩ ⟨78,by decide⟩
def mac : Ops :=
  [.mul ⟨91,by decide⟩ ⟨91,by decide⟩ ⟨92,by decide⟩,
   .add ⟨80,by decide⟩ ⟨91,by decide⟩ ⟨80,by decide⟩]

def body : Text :=
  .seq (block dec) (.seq (block loadLeft) (.seq (block loadRight) (block mac)))
def code : Text := .seq (block init) (.whilePos ⟨81,by decide⟩ body)
def cost (n : ℕ) := 2 + (n*(11+3)+3)

theorem term_width (hx : FitsTable w X) (hc : FitsTable b C)
    (i : Fin m) (j : Fin n) : Edge.Fits (w+b) (fun k => X i k * C k j) :=
  fun k => (LinftySVP.Random.bits_mul_le _ _).trans (Nat.add_le_add (hx i k) (hc k j))

theorem result_width (hx : FitsTable w X) (hc : FitsTable b C) :
    FitsTable (productWidth n w b) (X*C) := by
  intro i j
  rw [Matrix.mul_apply,← tail_end]
  exact tail_bits (term_width hx hc i j) 0

theorem init_run (sp : Space W d m n) (dim : s 200 = n) :
    Runs W (block init) s 2 scratch (fun u => u 80 = 0 ∧ u 81 = n) := by
  have reg := Grid.room sp
  have nw := address_word sp.cols
  simp at nw
  have safe : safeBlock W init s := by
    simp [init,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,dim]
    omega
  have wr : writesIn scratch init s := by
    simp [init,scratch,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  simp [init,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,dim]

theorem dec_run (sp : Space W d m n) (k : Fin n)
    (rd : s 81 = (k.val+1 : ℕ)) (one : s 79 = 1) :
    Runs W (block dec) s 1 {81} (fun u => u 81 = k.val) := by
  have reg := Grid.room sp
  have mw : widthOf ((k.val : ℤ)+1) ≤ (W.env 0).width := by
    simpa using (address_word (w := W) (i := k.val+1) (k.isLt.trans_le sp.cols))
  have ow := address_word (w := W) (i := 1) (by omega)
  simp at ow
  have safe : safeBlock W dec s := by
    simp [dec,safeBlock,safeOp,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.instruction,
      memoryAddresses,operands,rd,one]
    omega
  have wr : writesIn {81} dec s := by
    simp [dec,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  simp [dec,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,rd,one]

theorem mac_run {x y z : ℤ} (reg : 256 < W.hi) (left : s 91 = x)
    (right : s 92 = y) (acc : s 80 = z)
    (hx : widthOf x ≤ w) (hy : widthOf y ≤ b) (hz : widthOf z ≤ (W.env 0).width)
    (wide : w+b ≤ (W.env 0).width) :
    Runs W (block mac) s 2 {80,91} (fun u => u 80 = x*y+z) := by
  have bound := LinftySVP.Random.bits_mul_le x y
  have safe : safeBlock W mac s := by
    simp [mac,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,left,right,acc]
    omega
  have wr : writesIn {80,91} mac s := by
    simp [mac,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  simp [mac,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,left,right,acc]

#print axioms code
#print axioms result_width
#print axioms mac_run
end Dot
end CVPRelease.PivotUse
