import ExactCVP.ReleaseShearMatrixRAMPlaced

/-! # Physical handoff to the integer matrix-vector and circular key programs -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

variable {a : Request} {W : Window} {s u : Memory}

variable {q r w : ℕ} {x : Fin a.n → ℤ}

/-- The client pointers are in 217 and 218. The vector is read after
materialization, so it may even be one of the newly written arrays. -/
structure Vector (a : Request) (q r : ℕ) (x : Fin a.n → ℤ) (s : Memory) : Prop where
  src : s 217 = (q : ℤ)
  dst : s 218 = (r : ℤ)
  data : Edge.RowAt s q x

/-- A caller-supplied vector in a separate high buffer survives construction. -/
structure Saved (a : Request) (q r : ℕ) (x : Fin a.n → ℤ) (s : Memory) : Prop where
  vector : Vector a q r x s
  high : 256 < q
  free : Disjoint (rg q a.n) (buffers a)

theorem Saved.after (v : Saved a q r x s) (l : Layout a W) (out : Result a s u) :
    Vector a q r x u := by
  have desc (p : ℕ) (lo : 40 ≤ p) (hi : p ≤ 255) := out.frame p (l.reg p lo hi)
  refine ⟨(desc 217 (by decide) (by decide)).trans v.vector.src,
    (desc 218 (by decide) (by decide)).trans v.vector.dst,fun i => ?_⟩
  have free := Finset.disjoint_left.mp v.free (in_range i.isLt)
  have high := v.high
  exact (out.frame _ (by rw [writes,Finset.mem_union,mem_scratch]
                         exact not_or.mpr ⟨by omega,free⟩)).trans (v.vector.data i)

def argsSet : Finset ℕ := rg 210 7

theorem untouched {p : ℕ} (hi : 256 < p) (fr : SameOutside argsSet s u) (j : ℕ) :
    u (p+j) = s (p+j) := fr _ (by rw [argsSet,mem_rg]; omega)

theorem Output.preserve (o : Output a s) (l : Layout a W) (fr : SameOutside argsSet s u) :
    Output a u :=
  ⟨fun i j => (untouched (l.mat.trans_le (Nat.le_add_right ..)) fr _).trans (o.matrix i j),
   fun i => (untouched l.diag fr _).trans (o.diagonal i),
   fun i j => (untouched (l.lift.trans_le (Nat.le_add_right ..)) fr _).trans (o.binary i j)⟩

/-- Move the square pointer before replacing 214. The unscaled entry
does not need the multiplier word. -/
def imageOps : Ops :=
  [.const r[216] 1, .mul r[210] r[25] r[216], .mul r[211] r[25] r[216],
   .mul r[212] r[214] r[216], .mul r[213] r[217] r[216], .mul r[214] r[218] r[216]]

def imageText : Text := .seq text (.seq (block imageOps) MatVec.imageText)
def imageTicks (a : Request) := ticks a + (6 + MatVec.ticks a.n a.n)
def imageWrites (a : Request) (r : ℕ) := writes a ∪ (argsSet ∪ MatVec.writes r a.n)

theorem image_setup (l : Layout a W) (h : Ready a s)
    (v : Vector a q r x s) (high : 256 < q) (endq : q ≤ W.hi) (endr : r ≤ W.hi) :
    ∃ u, ExactRun W (block imageOps) s u 6 argsSet ∧ MatVec.Args a.mat q r a.n a.n (s 215) true u ∧
      Edge.RowAt u q x := by
  have room := l.room
  have wide := l.wide
  have wn : bits (s 25) ≤ (W.env 0).width := h.dimN ▸ address_word l.n_le
  have wm : bits (s 214) ≤ (W.env 0).width := h.mat ▸ address_word
    ((Nat.le_add_right ..).trans l.matEnd)
  have wq : bits (s 217) ≤ (W.env 0).width := v.src ▸ address_word endq
  have wr : bits (s 218) ≤ (W.env 0).width := v.dst ▸ address_word endr
  have safe : safeBlock W imageOps s := by
    simp [imageOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,wn,wm,wq,wr]
    omega
  have wrt : writesIn argsSet imageOps s := by
    simp [imageOps,writesIn,Named.Op.lower,writeAddress,argsSet]
  have tr := ExactRun.ofBlock imageOps safe wrt
  refine ⟨_,tr,?_,?_⟩
  · constructor <;> simp [imageOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      h.dimN,h.mat,v.src,v.dst]
  · intro i
    exact (untouched high tr.frame i.val).trans (v.data i)

theorem image_client (out : Output a s) (lay : MatVec.Layout W a.mat q r a.n a.n)
    {b : ℤ} (args : MatVec.Args a.mat q r a.n a.n b true s)
    (vec : Edge.RowAt s q x) (fit : Edge.Fits w x)
    (wide : 3*max w (ShearRAM.shearBits a.J) ≤ W.width) :
    ∃ u, ExactRun W MatVec.imageText s u (MatVec.ticks a.n a.n) (MatVec.writes r a.n) ∧
      WordsAt u r (vw (Shear.applyT a.M a.J x)) ∧ WordsAt u a.mat (zm a.T) := by
  have data : MatVec.Inputs a.mat q (max w (ShearRAM.shearBits a.J)) a.T x s :=
    ⟨out.matrix,vec,fun i j => (ShearRAM.shear_word a.M a.J i j).trans (le_max_right ..),
      fun i => (fit i).trans (le_max_left ..)⟩
  obtain ⟨u,path,ans,_⟩ := MatVec.image_exact lay args data wide
  rw [Shear.applyT_eq]
  exact ⟨u,path,Edge.rowAt_iff_words.mp ans,
    Edge.tableAt_iff_words.mp (lay.sources out.matrix vec path.frame).1⟩

theorem image_exact (l : Layout a W) (h : Input a s)
    (lay : MatVec.Layout W a.mat q r a.n a.n) (v : Saved a q r x s)
    (fit : Edge.Fits w x) (wide : 3*max w (ShearRAM.shearBits a.J) ≤ W.width) :
    ∃ u, ExactRun W imageText s u (imageTicks a) (imageWrites a r) ∧
      WordsAt u r (vw (Shear.applyT a.M a.J x)) ∧ WordsAt u a.mat (zm a.T) := by
  obtain ⟨t,path,out⟩ := exact_run l h
  obtain ⟨y,move,args,vec⟩ := image_setup l out.ready (v.after l out) v.high
    ((Nat.le_add_right ..).trans lay.vectorEnd) ((Nat.le_add_right ..).trans lay.outputEnd)
  obtain ⟨u,client,ans⟩ := image_client (out.output.preserve l move.frame) lay args vec fit wide
  exact ⟨u,(path.toExactRun.enlarge Finset.subset_union_left).seq
    ((move.enlarge (Finset.subset_union_left.trans Finset.subset_union_right)).seq
      (client.enlarge (Finset.subset_union_right.trans Finset.subset_union_right))),ans⟩

theorem image_runs (l : Layout a W) (h : Input a s)
    (lay : MatVec.Layout W a.mat q r a.n a.n) (v : Saved a q r x s)
    (fit : Edge.Fits w x) (wide : 3*max w (ShearRAM.shearBits a.J) ≤ W.width) :
    Runs W imageText s (imageTicks a) (imageWrites a r) (fun u =>
      WordsAt u r (vw (Shear.applyT a.M a.J x)) ∧ WordsAt u a.mat (zm a.T)) := by
  obtain ⟨_,path,ans⟩ := image_exact l h lay v fit wide
  exact path.runs ans

end CVPRelease.ShearMatrixRAM

