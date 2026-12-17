import ExactCVP.ReleaseFlagMulLayout

/-!
# Column-major product

The grid counts output columns in 76 and coordinates in 78. The inner
countdown in 81 is independent of the grid stride. Both loads use it as
a row index, with respective strides m and n.
-/

namespace CVPRelease.FlagMul

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (FitsTable TableAt RowAt)
open PivotUse
local notation "Mem" => LinftySVP.Algorithm.Memory
local notation "widthOf" => LinftySVP.Algorithm.bits

open ScoreRAM (tail_bits tail_start tail_end tail_step)

variable {W : Window} {m n x a b d wx wu wv : ℕ} {s u : Mem}
    {X : Data m n} {y : Column m} {U V : Tiny.Change n}

namespace Columns

def init : Ops :=
  [.const ⟨80,by decide⟩ 0, .add ⟨81,by decide⟩ ⟨211,by decide⟩ ⟨80,by decide⟩]

/-- Read the coordinate of column k at x + k*m + r. -/
def readX : Ops :=
  fetch ⟨91,by decide⟩ ⟨212,by decide⟩ ⟨210,by decide⟩ ⟨81,by decide⟩ ⟨78,by decide⟩

/-- Read the coefficient of that column at b + k*n + j. -/
def readV : Ops :=
  fetch ⟨92,by decide⟩ ⟨214,by decide⟩ ⟨211,by decide⟩ ⟨81,by decide⟩ ⟨76,by decide⟩

def body : Text :=
  .seq (block Dot.dec) (.seq (block readX) (.seq (block readV) (block Dot.mac)))

def kernel : Text := .seq (block init) (.whilePos ⟨81,by decide⟩ body)

def text : Text := Grid.text ⟨211,by decide⟩ ⟨215,by decide⟩ kernel

def ticks (m n : ℕ) := Grid.ticks n m (Dot.cost n)

theorem init_run (lay : BasisLayout W x b d m n) (dim : s 211 = n) :
    Runs W (block init) s 2 scratch (fun u => u 80 = 0 ∧ u 81 = n) := by
  have reg := Grid.room lay.space
  have nw := address_word lay.space.rows
  simp at nw
  have safe : safeBlock W init s := by
    simp [init,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,dim]
    omega
  have wr : writesIn scratch init s := by
    simp [init,scratch,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  simp [init,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply,dim]

theorem step (lay : BasisLayout W x b d m n) (h : BasisInput x b d X y V s)
    (hx : FitsTable wx X) (hv : FitsTable wv V)
    (wide : productWidth n wx wv ≤ (W.env 0).width)
    (j : Fin n) (r : Fin m) (col : s 76 = j.val) (coord : s 78 = r.val) (one : s 79 = 1)
    (k : Fin n) (cur : Dot.Cursor s (rowsOf X) V r j (k.val+1) u) :
    Runs W body u 11 scratch (Dot.Cursor s (rowsOf X) V r j k.val) := by
  have sub : {81} ∪ ({90,91} ∪ ({90,92} ∪ {80,91})) ⊆ scratch := by
    intro i hi
    simp [scratch] at hi ⊢
    omega
  have inner : scratch ⊆ basisWrites d m n :=
    Finset.Subset.trans (Grid.scratch_sub ..) (columns_sub ..)
  have wsum : wx+wv ≤ (W.env 0).width := (Nat.le_add_right ..).trans wide
  refine Read.widen (t := 1+(4+(4+2))) ?_ sub le_rfl
  apply (Dot.dec_run lay.rightSpace k cur.count ((cur.frame 79 (by decide)).trans one)).seq
  intro t ft idx
  have kept := cur.frame.trans (ft.mono (by simp [scratch]))
  have data := h.keep lay (kept.mono inner)
  have left : t (addr x m k.val r.val) = X k r := data.packed.col k r
  have loadX := fetch_run 91 212 210 81 78 k r (by decide) (by decide)
    lay.xHigh lay.columnRoom data.base data.rows idx ((kept 78 (by decide)).trans coord)
    (by rw [left]; exact (hx k r).trans (by omega))
  apply loadX.seq
  intro v fv valX
  have kept' := kept.trans (fv.mono (by decide))
  have data' := h.keep lay (kept'.mono inner)
  have right : v (addr b n k.val j.val) = V k j := data'.factor k j
  have loadV := fetch_run 92 214 211 81 76 k j (by decide) (by decide)
    lay.vHigh lay.rightSpace.stop data'.right data'.cols
    ((fv 81 (by decide)).trans idx) ((kept' 76 (by decide)).trans col)
    (by rw [right]; exact (hv k j).trans (by omega))
  apply loadV.seq
  intro z fz valV
  have acc := (fz 80 (by decide)).trans ((fv 80 (by decide)).trans
    ((ft 80 (by decide)).trans cur.acc))
  have width := tail_bits (Dot.term_width (rows_fit hx) hv r j) (k.val+1)
  apply (Dot.mac_run (Grid.room lay.space) ((fz 91 (by decide)).trans (valX.trans left))
    (valV.trans right) acc (hx k r) (hv k j) (width.trans wide) wsum).result
  intro w fw out
  refine ⟨(kept'.trans (fz.mono (by decide))).trans (fw.mono (by decide)),
    (fw 81 (by decide)).trans ((fz 81 (by decide)).trans ((fv 81 (by decide)).trans idx)), ?_⟩
  rw [tail_step]
  exact out

theorem computes (lay : BasisLayout W x b d m n) (h : BasisInput x b d X y V s)
    (hx : FitsTable wx X) (hv : FitsTable wv V)
    (wide : productWidth n wx wv ≤ (W.env 0).width) :
    Grid.Computes W d s (GramRebase.multiply X V) kernel (Dot.cost n) := by
  intro j r t fr col coord one
  have inputs := h.keep lay (fr.mono (columns_sub ..))
  apply (init_run lay inputs.cols).seq_same
  intro v fv start
  have ready : Dot.Cursor t (rowsOf X) V r j n v :=
    ⟨fv,start.2,by rw [tail_start]; exact start.1⟩
  have loop : Runs W (.whilePos 81 body) v (n*(11+3)+3) scratch
      (Dot.Cursor t (rowsOf X) V r j 0) := by
    apply Runs.countdown (r := 81) (I := Dot.Cursor t (rowsOf X) V r j) (Grid.room lay.space)
      (by simp [scratch]) lay.space.rows ready (fun _ _ c => c.count) (fun _ _ c => c.stable)
    intro k z hk cur
    exact step lay inputs hx hv wide j r col coord one ⟨k,hk⟩ cur
  apply loop.result
  intro w _ done
  rw [cell_eq]
  exact ⟨done.acc.trans ((tail_end _).trans Matrix.mul_apply.symm),
    (Dot.result_width (rows_fit hx) hv r j).trans wide⟩

theorem run (lay : BasisLayout W x b d m n) (h : BasisInput x b d X y V s)
    (stride : s 200 = m) (hx : FitsTable wx X) (hv : FitsTable wv V)
    (wide : productWidth n wx wv ≤ (W.env 0).width) :
    Runs W text s (ticks m n) (area d n m) (fun u => TableAt u d (GramRebase.multiply X V)) :=
  Grid.run (rows := 211) (dst := 215) lay.space (by decide) (by decide)
    h.cols h.dst stride (computes lay h hx hv wide)

theorem ticks_eq (m n : ℕ) : ticks m n = n*(m*(14*n+13)+9)+7 := by
  unfold ticks Grid.ticks Dot.cost
  ring

theorem coinFree : RSA.Machine.Primitives.coinFree (lowered text) = true := by decide +kernel

#print axioms text
#print axioms init_run
#print axioms step
#print axioms computes
#print axioms run
#print axioms coinFree

end Columns

end CVPRelease.FlagMul

