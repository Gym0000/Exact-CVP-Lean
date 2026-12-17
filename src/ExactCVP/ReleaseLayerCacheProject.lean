import ExactCVP.ReleaseLayerCacheLayout

/-! # The true cut, scaled suffix and full rectangular transfer -/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {g F m n k w e : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {A : Basis m n} {t : Fin m → ℚ}
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open ColumnRAM (env_width)

theorem load_exact (l : Layout g F m n) (r : Room W F m n k)
    (h : Input g F X y D k v) (hk : k ≤ n) (hd : bits D ≤ W.width) :
    ∃ u, ExactRun W (block loadOps) v u 7 (prepareWrites F m n k) ∧
      CutGram.CutInput F g X y k u ∧ u 243 = D := by
  have gl := r.gram l
  have room := gl.room
  have pe := gl.pEnd
  have qe := gl.qEnd
  have lo := l.high
  rw [Nat.succ_mul] at pe
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word r.count
  have wg : addressBits g ≤ (W.env 0).width := address_word (i := g) (by omega)
  have wf : addressBits F ≤ (W.env 0).width := address_word (i := F) (by omega)
  have wk : addressBits k ≤ (W.env 0).width := address_word (hk.trans r.count)
  have wd := hd.trans (env_width _)
  have safe : safeBlock W loadOps v := by
    simp [loadOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.dim, h.rank, h.base, h.den, h.cursor,
      h.offset, wm, wn, wg, wf, wk, wd]
    omega
  have wr : writesIn (prepareWrites F m n k) loadOps v := by
    simp [loadOps, writesIn, Named.Op.lower, writeAddress, prepareWrites, mem_region]
  have path := ExactRun.ofBlock _ safe wr
  refine ⟨_, path, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  case refine_5 =>
    intro j hj i
    have endg := l.stop
    rw [Nat.succ_mul] at endg
    have := Nat.mul_le_mul_right m hj
    exact (path.frame _ (by rw [prepareWrites,mem_region]; omega)).trans (h.original j hj i)
  all_goals
    simp [loadOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.dim, h.rank, h.base, h.den, h.cursor, h.offset]

/-- The transpose ends with these live registers. In particular the scale
comes from the multiplication in shapeOps, before the pointer calculation. -/
structure Projected (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (v : Memory) : Prop where
  views : Views F X y k v
  zero : v 217 = 0
  dim : v 230 = ↑m
  rank : v 231 = ↑(n-k)
  cols : v 206 = ↑(source F m k)
  den : v 234 = scale X y D k
  mat : v 232 = ↑(matrix F m n)
  vec : v 216 = ↑(target F m n k)

theorem trans_packed (hf : 265 ≤ F) (hk : k ≤ n)
    (mat : Edge.TableAt v (F+k*m) (fun j i => projected X y k i j))
    (row : Edge.RowAt v (F+k*m+m*(n-k)) (GramCore.run X y k).target)
    (fr : SameOutside (WindowTable.transWrites (matrix F m n) m (n-k)) v u) :
    GramRAM.Packed u (source F m k) (columns X y k) (rhs X y k) := by
  have p : GramRAM.Packed v (source F m k) (columns X y k) (rhs X y k) := by
    apply GramRAM.packed_iff.mpr
    refine ⟨mat, ?_⟩
    rw [Nat.mul_comm (n-k)]
    exact row
  intro j hj i
  have top := suffix_end F m hk
  rw [Nat.succ_mul] at top
  have := Nat.mul_le_mul_right m hj
  have low : F ≤ source F m k := Nat.le_add_right ..
  exact (fr _ (by rw [WindowTable.mem_trans]; omega)).trans (p j hj i)

theorem project_exact (l : Layout g F m n) (r : Room W F m n k)
    (h : Input g F X y D k v) (hk : k ≤ n)
    (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (wide : 3*GramActual.field m n w ≤ W.width)
    (hd : bits D ≤ W.width) :
    ∃ u, ExactRun W projectText v u (projectTicks m n k) (prepareWrites F m n k) ∧
      Projected F X y D k u := by
  have gl := r.gram l
  have hf := l.front
  obtain ⟨a,b,c,d,f⟩ := order F m n k
  have mag : GramActual.field m n w ≤ W.width := by omega
  obtain ⟨s,load,input,den⟩ := load_exact l r h hk hd
  obtain ⟨z,cut,done⟩ := CutGram.cut_exact gl input hk ind small wide
  have saved := (cut.frame 243 (by rw [CutGram.mem_writes]; omega)).trans den
  obtain ⟨x,shape,args,dim,stride,prod⟩ := WindowTable.shape_exact gl hk done saved hd mag
  obtain ⟨mat,row⟩ := WindowTable.slice (by omega) hk done shape.frame
  have zero := (shape.frame 217 (by decide)).trans done.exhausted
  have top : WeightJoin.rowBase (matrix F m n) m (n-k) ≤ W.hi :=
    d.trans (f.le.trans r.top)
  obtain ⟨u,tr,ptr,tptr,table,vec⟩ := WindowTable.transpose_exact (by omega)
    (WindowTable.base_eq F m hk) ((Nat.sub_le n k).trans r.count) top args zero dim mat row
    (fun i j => (done.magnitude.2.1 (Pick.offset k j) i).trans mag)
    (fun i => (done.magnitude.2.2 i).trans mag)
  have keep (i : ℕ) (hi : i = 206 ∨ i = 217 ∨ i = 230 ∨ i = 231 ∨ i = 234) :
      u i = x i := by
    apply tr.frame
    rw [WindowTable.mem_trans]
    change _ ∨ _ ∨ _ ∨ _ ∨ matrix F m n ≤ i ∧ _ → False
    omega
  have sub : CutGram.writes F m n ⊆ prepareWrites F m n k := by
    intro i hi
    rw [CutGram.mem_writes, ← matrix_eq] at hi
    rw [prepareWrites, mem_region]
    omega
  have sh : WindowTable.shapeRegs ⊆ prepareWrites F m n k := by
    intro i hi
    simp only [WindowTable.shapeRegs, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [prepareWrites, mem_region]
    omega
  have st : WindowTable.transWrites (matrix F m n) m (n-k) ⊆ prepareWrites F m n k := by
    intro i hi
    rw [WindowTable.mem_trans] at hi
    change _ ∨ _ ∨ _ ∨ _ ∨ _ ∧ i < pivots F m n k at hi
    rw [prepareWrites, mem_region]
    omega
  exact ⟨u, load.seq ((cut.enlarge sub).seq ((shape.enlarge sh).seq (tr.enlarge st))),
    ⟨trans_packed hf hk mat row tr.frame, table, vec⟩, (keep 217 (by omega)).trans zero,
    (keep 230 (by omega)).trans dim, (keep 231 (by omega)).trans stride,
    (keep 206 (by omega)).trans args.base, (keep 234 (by omega)).trans prod, ptr, tptr⟩

#print axioms load_exact
#print axioms trans_packed
#print axioms project_exact

end CVPRelease.LayerCache
