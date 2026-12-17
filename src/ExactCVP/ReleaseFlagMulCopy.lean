import ExactCVP.ReleaseFlagMulColumns

/-!
# Preparing the two grids and copying the target

The first grid has n rows of m words. The second has one row of m
words and uses exactly the same stride register. Its load reads the
last input column with the runtime index n.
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

variable {W : Window} {m n x a b d wx wu wv : ℕ} {s u : Mem}
    {X : Data m n} {y : Column m} {U V : Tiny.Change n}

def prepare : Ops :=
  [.const ⟨200,by decide⟩ 0,
   .add ⟨200,by decide⟩ ⟨210,by decide⟩ ⟨200,by decide⟩,
   .const ⟨201,by decide⟩ 1,
   .mul ⟨202,by decide⟩ ⟨211,by decide⟩ ⟨210,by decide⟩,
   .add ⟨202,by decide⟩ ⟨215,by decide⟩ ⟨202,by decide⟩,
   .add ⟨216,by decide⟩ ⟨202,by decide⟩ ⟨210,by decide⟩]

structure Prepared (d m n : ℕ) (s : Mem) : Prop where
  stride : s 200 = m
  one : s 201 = 1
  target : s 202 = (d+n*m : ℕ)
  square : s 216 = FlagMul.square d m n

theorem prepare_run (lay : BasisLayout W x b d m n) (h : BasisInput x b d X y V s) :
    Runs W (block prepare) s 6 (basisWrites d m n) (Prepared d m n) := by
  have reg := Grid.room lay.space
  have mw := address_word lay.space.cols
  have ow : widthOf 1 ≤ (W.env 0).width := address_word (w := W) (i := 1) (by omega)
  have nw := address_word lay.space.rows
  have cap := lay.space.stop
  have dw := address_word (w := W) (i := d) (by omega)
  have prod := address_word (w := W) (i := n*m) (by omega)
  have target := address_word cap
  simp only [Nat.cast_add, Nat.cast_mul] at prod target
  have safe : safeBlock W prepare s := by
    simp [prepare,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,h.rows,h.cols,h.dst]
    simp at mw nw dw ow
    omega
  have wr : writesIn (basisWrites d m n) prepare s := by
    simp [prepare,mem_basisWrites,writesIn,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  constructor <;> simp [prepare,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply,h.rows,h.cols,h.dst,square_eq]

theorem Prepared.keep {p i j : ℕ} (h : Prepared d m n s) (sp : Space W p i j)
    (fr : SameOutside (area p i j) s u) : Prepared d m n u :=
  ⟨(fr _ (Grid.outside sp (by decide) (by decide))).trans h.stride,
   (fr _ (Grid.outside sp (by decide) (by decide))).trans h.one,
   (fr _ (Grid.outside sp (by decide) (by decide))).trans h.target,
   (fr _ (Grid.outside sp (by decide) (by decide))).trans h.square⟩

namespace Copy

def load : Text :=
  block (fetch ⟨80,by decide⟩ ⟨212,by decide⟩ ⟨210,by decide⟩ ⟨211,by decide⟩ ⟨78,by decide⟩)

def text : Text := Grid.text ⟨201,by decide⟩ ⟨202,by decide⟩ load

def ticks (m : ℕ) := Grid.ticks 1 m 4

theorem ticks_eq (m : ℕ) : ticks m = 12*m + 16 := by
  unfold ticks Grid.ticks
  ring

theorem computes (lay : BasisLayout W x b d m n) (h : BasisInput x b d X y V s)
    (hy : Edge.Fits wx y) (wide : wx ≤ (W.env 0).width) :
    Grid.Computes W (d+n*m) s (fun _ : Fin 1 => y) load 4 := by
  intro _ r t fr _ coord _
  have data := h.keep lay (fr.mono (target_sub ..))
  have get : t (addr x m (Fin.last n).val r.val) = y r := data.packed.target r
  have width := (hy r).trans wide
  have path := fetch_run 80 212 210 211 78 (Fin.last n) r (by decide) (by decide)
    lay.xHigh lay.inputRoom data.base data.rows data.cols coord (by rw [get]; exact width)
  exact path.mono (by decide) le_rfl (fun _ _ out => ⟨out.trans get,width⟩)

theorem run (lay : BasisLayout W x b d m n) (h : BasisInput x b d X y V s)
    (p : Prepared d m n s) (hy : Edge.Fits wx y) (wide : wx ≤ (W.env 0).width) :
    Runs W text s (ticks m) (area (d+n*m) 1 m) (fun u => RowAt u (d+n*m) y) := by
  apply (Grid.run (rows := 201) (dst := 202) lay.target (by decide) (by decide)
    p.one p.target p.stride (computes lay h hy wide)).result
  intro t _ out
  simpa using out 0

theorem coinFree : RSA.Machine.Primitives.coinFree (lowered text) = true := by decide +kernel

#print axioms prepare
#print axioms prepare_run
#print axioms text
#print axioms run
#print axioms coinFree

end Copy

end CVPRelease.FlagMul

