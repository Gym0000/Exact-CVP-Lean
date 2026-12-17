import ExactCVP.ReleaseWindowTableTransfer

/-! # Composition from resident columns through the last child -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

open Edge (ExactRun)
open ColumnRAM (env_width)
variable {W : Window} {u v : Memory} {a c f m n k N n₀ w : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {xs : List (Coeff (n-k))}

theorem Layout.high (l : Layout a c f m n k N) : 257 < f :=
  l.colsHigh.trans_le ((Nat.le_add_right ..).trans l.colsEnd)

theorem base_high (hf : 257 < f) : 258 ≤ base f m n := by unfold base; omega

theorem base_eq (f m : ℕ) (hk : k ≤ n) :
    base f m n = f+k*m + m*(n-k) + m := by
  rw [base, Nat.mul_comm m, Nat.add_assoc f (k*m), ← Nat.add_mul, Nat.add_sub_of_le hk]

theorem Layout.gram (l : Layout a c f m n k N) (hn : n ≤ W.hi)
    (top : next f m n k N ≤ W.hi) : GramRAM.GramLayout W f a m n := by
  have stop : f + (n+1)*m ≤ W.hi := by
    rw [Nat.succ_mul]
    unfold next scoreBase rowBase targetBase base at top
    omega
  have orig := l.colsEnd
  refine ⟨l.high, l.colsHigh, stop, by omega, hn, Finset.disjoint_left.mpr ?_⟩
  intro i hi hj
  rw [mem_rg] at hi hj
  omega

/-- Five persistent WeightJoin registers and all three arrays. -/
structure Arrays (f : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (n-k))) (u : Memory) : Prop where
  dim : u 230 = ↑m
  stride : u 231 = ↑(n-k)
  ptr : u 232 = ↑(base f m n)
  count : u 233 = ↑xs.length
  multiplier : u 234 = scale X y D k
  cursor : u 239 = ↑(next f m n k xs.length)
  mat : Edge.TableAt u (base f m n) (projected X y k)
  target : Edge.RowAt u (targetBase (base f m n) m (n-k)) (GramCore.run X y k).target
  rows : Edge.TableAt u (rowBase (base f m n) m (n-k)) xs.get

def arrayWrites (f m n k N : ℕ) :=
  CutGram.writes f m n ∪ (shapeRegs ∪ (transWrites (base f m n) m (n-k) ∪
    appendWrites (base f m n) m (n-k) N))

theorem array_sub (f m n k N : ℕ) : arrayWrites f m n k N ⊆ writes f m n k N := by
  intro i hi
  simp only [arrayWrites, Finset.mem_union, CutGram.mem_writes, shapeRegs, Finset.mem_insert,
    Finset.mem_singleton, mem_trans, mem_append, rowBase, scoreBase, targetBase, base,
    Nat.succ_mul] at hi
  rw [mem_writes]
  unfold next scoreBase rowBase targetBase base
  omega

theorem array_keep (hf : 257 < f) (fr : SameOutside (arrayWrites f m n k N) v u)
    (j : ℕ) (hj : j = 56 ∨ j = 57 ∨ j = 245) : u j = v j := by
  apply fr
  simp only [arrayWrites, Finset.mem_union, CutGram.mem_writes, shapeRegs, Finset.mem_insert,
    Finset.mem_singleton, mem_trans, mem_append, rowBase, scoreBase, targetBase, base]
  omega

theorem slice (hf : 257 < f) (hk : k ≤ n)
    (done : CutGram.Computed f a w X y k v) (fr : SameOutside shapeRegs v u) :
    Edge.TableAt u (f+k*m) (fun j i => projected X y k i j) ∧
      Edge.RowAt u (f+k*m+m*(n-k)) (GramCore.run X y k).target := by
  have keep (j : ℕ) (hj : f ≤ j) : u j = v j :=
    fr _ (by simp only [shapeRegs, Finset.mem_insert, Finset.mem_singleton]; omega)
  constructor
  · intro j i
    rw [keep _ (by omega), Nat.add_assoc f, ← Nat.add_mul]
    exact done.final.ys.col (Pick.offset k j) i
  · intro i
    rw [keep _ (by omega), Nat.mul_comm m, Nat.add_assoc f, ← Nat.add_mul, Nat.add_sub_of_le hk]
    exact done.final.ys.target i

/-- The exact physical path through the three gathers. No scalar data
apart from D and the count is touched by this phase. -/
theorem arrays_exact (l : Layout a c f m n k xs.length)
    (input : Input a c f X y D k xs n₀ v) (hk : k ≤ n)
    (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (hn : n ≤ W.hi) (top : next f m n k xs.length ≤ W.hi)
    (wide : 3 * GramActual.field m n w ≤ W.width) (hd : bits D ≤ W.width)
    (hw : xs.length.size ≤ W.width) (fit : Edge.FitsTable W.width xs.get) :
    ∃ u, ExactRun W arraysText v u (arrayTicks m n k xs.length)
      (arrayWrites f m n k xs.length) ∧ Arrays f X y D k xs u ∧ u 217 = 0 := by
  have hf := l.high
  have high : 258 ≤ base f m n := base_high hf
  have hc := l.childHigh
  have stop := l.childEnd
  have sep : c + xs.length*(n-k) ≤ base f m n :=
    stop.trans (by unfold base; omega)
  have hh := (Nat.sub_le n k).trans hn
  have bound : rowBase (base f m n) m (n-k) ≤ W.hi :=
    (Nat.le_add_right ..).trans top
  have gl := l.gram hn top
  have mag : GramActual.field m n w ≤ W.width := by omega
  obtain ⟨b,cut,done⟩ := CutGram.cut_exact gl input.cut hk ind small wide
  have den := (cut.frame 243 (by rw [CutGram.mem_writes]; omega)).trans input.den
  obtain ⟨d,shape,args,dim,stride,mul⟩ := shape_exact gl hk done den hd mag
  obtain ⟨mat,rhs⟩ := slice hf hk done shape.frame
  have zero := (shape.frame 217 (by decide)).trans done.exhausted
  obtain ⟨e,trans,ptr,tptr,table,row⟩ := transpose_exact (by omega)
    (base_eq f m hk) hh bound args zero dim mat rhs
    (fun i j => (done.magnitude.2.1 (Pick.offset k j) i).trans mag)
    (fun i => (done.magnitude.2.2 i).trans mag)
  have z := (trans.frame 217 (by rw [mem_trans]; omega)).trans zero
  have dm := (trans.frame 230 (by rw [mem_trans]; omega)).trans dim
  have st := (trans.frame 231 (by rw [mem_trans]; omega)).trans stride
  have prod := (trans.frame 234 (by rw [mem_trans]; omega)).trans mul
  have prior := chain cut (chain shape trans)
  have keep (i : ℕ) (hi : i = 233 ∨ i = 244 ∨ 256 < i ∧ i < f) : e i = v i := by
    apply prior.frame
    simp only [Finset.mem_union, CutGram.mem_writes, shapeRegs, Finset.mem_insert,
      Finset.mem_singleton, mem_trans, base]
    omega
  have data : Edge.TableAt e c xs.get := by
    intro i j
    have := Edge.flat_bound i j
    exact (keep _ (by omega)).trans (input.children i j)
  have len := (keep 233 (.inl rfl)).trans input.count
  obtain ⟨u,last,children,cur⟩ := append_exact hc sep hh top hw z
    ((keep 244 (.inr (.inl rfl))).trans input.origin) tptr dm st len data fit
  have pass (i : ℕ) (lo : 217 ≤ i) (hi : i ≤ 234) : u i = e i :=
    last.frame i (by rw [mem_append]; unfold rowBase targetBase; omega)
  refine ⟨u, chain cut (chain shape (chain trans last)),
    ⟨(pass 230 (by decide) (by decide)).trans dm, (pass 231 (by decide) (by decide)).trans st,
      (pass 232 (by decide) (by decide)).trans ptr, (pass 233 (by decide) (by decide)).trans len,
      (pass 234 (by decide) (by decide)).trans prod, cur, ?_, ?_, children⟩,
    (pass 217 (by decide) (by decide)).trans z⟩
  · intro i j
    have := Edge.flat_bound i j
    exact (last.frame _ (by rw [mem_append]; unfold rowBase targetBase; omega)).trans (table i j)
  · intro i
    exact (last.frame _ (by rw [mem_append]; unfold rowBase targetBase; omega)).trans (row i)

#print axioms array_sub
#print axioms array_keep
#print axioms slice
#print axioms arrays_exact

end CVPRelease.WindowTable
