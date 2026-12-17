import ExactCVP.ReleasePivotUseView

/-!
# A fixed rectangular writer with a scalar subroutine in registers 80–99
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open Split (IntTable)

noncomputable def scratch : Finset ℕ := insert ctl (Finset.Icc 80 99)

noncomputable def area (p m n : ℕ) : Finset ℕ :=
  insert ctl (Finset.Icc 75 99 ∪ Finset.Ico p (p+m*n))

structure Space (W : Window) (p m n : ℕ) : Prop where
  high : 257 < p
  stop : p + m*n ≤ W.hi
  rows : m ≤ W.hi
  cols : n ≤ W.hi

namespace Grid

/-- The two loops count down. Register 77 retains the start of the output. -/
def start (rows dst : Fin 256) : Ops :=
  [.const ⟨79,by decide⟩ 1, .const ⟨75,by decide⟩ 0,
   .add ⟨76,by decide⟩ rows ⟨75,by decide⟩, .add ⟨77,by decide⟩ dst ⟨75,by decide⟩]

def nextRow : Ops :=
  [.sub ⟨76,by decide⟩ ⟨76,by decide⟩ ⟨79,by decide⟩,
   .sub ⟨75,by decide⟩ ⟨79,by decide⟩ ⟨79,by decide⟩,
   .add ⟨78,by decide⟩ ⟨200,by decide⟩ ⟨75,by decide⟩]
def nextCol : Ops := [.sub ⟨78,by decide⟩ ⟨78,by decide⟩ ⟨79,by decide⟩]

def send : Ops :=
  [.mul ⟨75,by decide⟩ ⟨76,by decide⟩ ⟨200,by decide⟩,
   .add ⟨75,by decide⟩ ⟨77,by decide⟩ ⟨75,by decide⟩,
   .add ⟨75,by decide⟩ ⟨75,by decide⟩ ⟨78,by decide⟩,
   .store ⟨75,by decide⟩ ⟨80,by decide⟩]

def cell (kernel : Text) : Text := .seq (block nextCol) (.seq kernel (block send))
def row (kernel : Text) : Text := .seq (block nextRow) (.whilePos ⟨78,by decide⟩ (cell kernel))

def text (rows dst : Fin 256) (kernel : Text) : Text :=
  .seq (block (start rows dst)) (.whilePos ⟨76,by decide⟩ (row kernel))

def ticks (m n cost : ℕ) := 4 + (m * (3 + (n * (1+(cost+4)+3)+3) + 3)+3)

variable {W : Window} {p m n k : ℕ} {s u : Mem}
    {rows dst : Fin 256} {A : IntTable m n} {kernel : Text}

theorem room (sp : Space W p m n) : 256 < W.hi := by
  have := sp.high
  have := sp.stop
  omega

theorem cellRoom (sp : Space W p m n) (i : Fin m) (j : Fin n) :
    addr p n i.val j.val < W.hi := by
  have := Edge.flat_bound i j
  have := sp.stop
  unfold addr
  omega

theorem scratch_sub (p m n : ℕ) : scratch ⊆ area p m n := by
  intro i h
  simp [area,scratch] at h ⊢
  omega

theorem outside {x : ℕ} (sp : Space W p m n) (lo : 99 < x) (hi : x < 256) :
    x ∉ area p m n := by
  have := sp.high
  simp [area,show ctl = 256 from rfl]
  omega

theorem start_run (sp : Space W p m n)
    (hr : 99 < rows.val) (hp : 99 < dst.val)
    (rd : s rows.val = m) (ptr : s dst.val = p) :
    Runs W (block (start rows dst)) s 4 (area p m n)
      (fun u => u 79 = 1 ∧ u 76 = m ∧ u 77 = p) := by
  have reg := room sp
  have rowTop := rows.isLt
  have dstTop := dst.isLt
  have cap := sp.stop
  have mw := address_word sp.rows
  have pw := address_word (w := W) (i := p) (by omega)
  have ow : widthOf 1 ≤ (W.env 0).width := address_word (w := W) (i := 1) (by omega)
  have zw : widthOf 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W (start rows dst) s := by
    simp (disch := omega) [start,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ite_eq_right,rd,ptr]
    simp at mw pw ow
    omega
  have wr : writesIn (area p m n) (start rows dst) s := by
    simp [start,area,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  simp (disch := omega) [start,evalBlock,Named.Op.lower,bank,
    LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,ite_eq_right,rd,ptr]

theorem row_run (sp : Space W p m n) (i : Fin m)
    (rd : s 76 = (i.val+1 : ℕ)) (one : s 79 = 1) (hn : s 200 = n) :
    Runs W (block nextRow) s 3 (Finset.Icc 75 78)
      (fun u => u 76 = i.val ∧ u 78 = n ∧ u 77 = s 77) := by
  have reg := room sp
  have mw : widthOf ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    simpa using (address_word (w := W) (i := i.val+1) (i.isLt.trans_le sp.rows))
  have nw := address_word sp.cols
  have ow : widthOf 1 ≤ (W.env 0).width := address_word (w := W) (i := 1) (by omega)
  have zw : widthOf 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W nextRow s := by
    simp [nextRow,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,rd,one,hn]
    simp at nw ow
    omega
  have wr : writesIn (Finset.Icc 75 78) nextRow s := by
    simp [nextRow,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  simp [nextRow,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,rd,one,hn]

theorem col_run (sp : Space W p m n) (j : Fin n)
    (rd : s 78 = (j.val+1 : ℕ)) (one : s 79 = 1) :
    Runs W (block nextCol) s 1 {78} (fun u => u 78 = j.val) := by
  have reg := room sp
  have mw : widthOf ((j.val : ℤ)+1) ≤ (W.env 0).width := by
    simpa using (address_word (w := W) (i := j.val+1) (j.isLt.trans_le sp.cols))
  have ow : widthOf 1 ≤ (W.env 0).width := address_word (w := W) (i := 1) (by omega)
  have safe : safeBlock W nextCol s := by
    simp [nextCol,safeBlock,safeOp,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.instruction,
      memoryAddresses,operands,rd,one]
    simp at ow
    omega
  have wr : writesIn {78} nextCol s := by
    simp [nextCol,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  simp [nextCol,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,rd,one]

theorem send_run (sp : Space W p m n) (i : Fin m) (j : Fin n) {v : ℤ}
    (ri : s 76 = i.val) (cj : s 78 = j.val) (hn : s 200 = n)
    (hp : s 77 = p) (val : s 80 = v) (hw : widthOf v ≤ (W.env 0).width) :
    Runs W (block send) s 4 {75,addr p n i.val j.val} (fun u => u (addr p n i.val j.val) = v) := by
  have reg := room sp
  have top := cellRoom sp i j
  unfold addr at top
  have iw := address_word (i.isLt.trans_le sp.rows).le
  have jw := address_word (j.isLt.trans_le sp.cols).le
  have pw := address_word (w := W) (i := p) (by omega)
  have nw := address_word sp.cols
  have mul := address_word (w := W) (i := i.val*n) (by omega)
  have rowW := address_word (w := W) (i := p+i.val*n) (by omega)
  have outW := address_word top.le
  simp only [Nat.cast_add,Nat.cast_mul] at mul rowW outW
  have eq : ((p : ℤ)+i.val*n+j.val).toNat = p+i.val*n+j.val := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,Int.toNat_natCast]
  have safe : safeBlock W send s := by
    simp [send,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ri,cj,hn,hp,val,eq]
    simp at iw jw pw nw
    omega
  have wr : writesIn {75,addr p n i.val j.val} send s := by
    simp [send,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress,
      LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply,ri,cj,hn,hp,eq,addr]
  apply Runs.block _ safe wr
  simp [send,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply,ri,cj,hn,hp,val,eq,addr]

#print axioms text
#print axioms send_run
end Grid
end CVPRelease.PivotUse
