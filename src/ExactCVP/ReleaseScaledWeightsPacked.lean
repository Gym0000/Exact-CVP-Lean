import ExactCVP.ReleaseScaledWeightsLayout

/-!
# Joint satisfiability of the optional linked input

These existence proofs describe the caller's entry memory only. They leave
all score, pair, weight and cumulative slots and both leaf destinations
unchanged from an arbitrary memory.
-/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open WeightJoin (scoreBase rowBase targetBase precision limit)
open GramRebase (projected scale)
open EndLeaf (Request)

variable {m d r k p : ℕ}

private theorem words_exist (u : Memory) (base : ℕ) (xs : List ℤ) :
    ∃ v, WordsAt v base xs ∧ SameOutside (rg base xs.length) u v := by
  induction xs generalizing base with
  | nil => exact ⟨u, wordsAt_nil _ _, SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨v, h, fr⟩ := ih (base+1)
    refine ⟨v.update base x, wordsAt_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro i
      rw [Finsupp.update_apply, ite_eq_right (show base+1+i.val ≠ base by omega)]
      exact h i
    · intro i hi
      rw [mem_rg, List.length_cons] at hi
      rw [Finsupp.update_apply, ite_eq_right (show i ≠ base by omega)]
      exact fr i (by rw [mem_rg]; omega)

def descriptors := rg 217 3 ∪ rg 230 8 ∪ rg 248 5 ∪ rg 254 2

private theorem bank (u : Memory) (q : Request d r m k) (p : ℕ) (S : ℤ)
    (a : PickRow.Bases) (mat dst : ℕ) :
    let V := Pick.qSq q.Q q.nOrig q.i
    let N := q.xs.length
    let b := precision N q.nOrig
    ∃ v, WeightJoin.Header p m (15*d+r-k) N S V b v ∧
      v 236 = (a.src : ℤ) ∧ v 237 = (mat : ℤ) ∧ v 219 = (dst : ℤ) ∧
      WordsAt v 248 [(15*d+r : ℕ),a.rows,a.vec,k,a.qs] ∧
      WordsAt v 254 [ScalarBounds.tapeBound q.base.leaf.w q.base.leaf.p,q.base.leaf.p] ∧
      SameOutside descriptors u v := by
  intro V N b
  obtain ⟨u₁, qa, f⟩ := words_exist u 217 [V.num,V.den,dst]
  obtain ⟨u₂, hd, g⟩ := words_exist u₁ 230 [m,(15*d+r-k : ℕ),p,N,S,b,a.src,mat]
  obtain ⟨u₃, rev, h⟩ := words_exist u₂ 248 [(15*d+r : ℕ),a.rows,a.vec,k,a.qs]
  obtain ⟨v, tail, j⟩ := words_exist u₃ 254
    [ScalarBounds.tapeBound q.base.leaf.w q.base.leaf.p,q.base.leaf.p]
  have qa' := wordsAt_frame qa ((g.union_trans h).union_trans j) (by
    apply Finset.disjoint_left.mpr
    simp only [mem_rg, Finset.mem_union, List.length_cons, List.length_nil]
    omega)
  have hd' := wordsAt_frame hd (h.union_trans j) (by
    apply Finset.disjoint_left.mpr
    simp only [mem_rg, Finset.mem_union, List.length_cons, List.length_nil]
    omega)
  have rev' := wordsAt_frame rev j (apart_disjoint (by simp [apart]))
  simp only [wordsAt_cons, wordsAt_nil, and_true] at qa' hd'
  obtain ⟨num,den,dest⟩ := qa'
  obtain ⟨dim,stride,base,count,sc,prec,src,sh⟩ := hd'
  exact ⟨v, ⟨dim,stride,base,count,sc,prec,num,den⟩, src, sh, dest, rev', tail,
    ((f.union_trans g).union_trans h).union_trans j⟩

/-- Only the descriptors and the two read-only input segments are fixed.
In particular the entire gap of 5N words keeps its old contents. -/
theorem packed_input (high : 258 ≤ p) (X : Data m (15*d+r)) (y : Column m)
    (D : ℤ) (q : Request d r m k) (tape : Scalar.Tape q.reader.count) (old : Memory) :
    let a := packed p q
    let mat := packedMatrix p q
    let dst := packedDest p q
    let o := scoreBase p m (15*d+r-k) q.xs.length
    ∃ u, RequestInput p X y D q u ∧ Side q tape a mat dst u ∧
      (∀ i < p, i ∉ descriptors → u i = old i) ∧
      (∀ i, o ≤ i → i < limit o q.xs.length → u i = old i) ∧
      ∀ i, a.vec ≤ i → u i = old i := by
  intro a mat dst o
  let M := projected X y k
  let v := (GramCore.run X y k).target
  let S := scale X y D k
  let tags := fun i => Pilot.B.tag (tape i)
  let input := zm (Matrix.of M) ++ (vw v ++ zm (Matrix.of q.xs.get))
  let rest := q.base.leaf.problem.rows ++ (q.base.leaf.problem.widths ++
    (vw tags ++ zm (Shear.T q.M q.J)))
  obtain ⟨u₀, header, src, sh, dest, rev, tail, low⟩ := bank old q p S a mat dst
  obtain ⟨u₁, data, mid⟩ := words_exist u₀ p input
  obtain ⟨u, side, top⟩ := words_exist u₁ a.rows rest
  have stop : p + input.length = o := by
    simp only [input, List.length_append, ShearRAM.matrix_length, vw, List.length_ofFn,
      o, scoreBase, rowBase, targetBase]
    omega
  have endAt : a.rows + rest.length = a.vec := by
    simp only [rest, List.length_append, q.base.leaf.problem.rows_length,
      q.base.leaf.problem.widths_length, vw, List.length_ofFn, ShearRAM.matrix_length,
      a, packed, bases]
    omega
  have middle : a.rows = limit o q.xs.length := rfl
  have order : o ≤ a.rows := by
    rw [middle]
    unfold limit WeightJoin.sums WeightJoin.weights WeightJoin.pairs
    omega
  have same (i : ℕ) (hi : i < p) : u i = u₀ i :=
    (top i (by rw [mem_rg]; omega)).trans (mid i (by rw [mem_rg]; omega))
  have stay (i : ℕ) (hi : p ≤ i) : u₀ i = old i := by
    apply low
    simp only [descriptors, Finset.mem_union, mem_rg]
    omega
  have orig := wordsAt_frame data top (apart_disjoint (by unfold apart; omega))
  simp only [input, ReverseRAM.array_append, ShearRAM.matrix_length,
    show (vw v).length = m from List.length_ofFn] at orig
  simp only [rest, ReverseRAM.array_append, q.base.leaf.problem.rows_length,
    q.base.leaf.problem.widths_length, show (vw tags).length = q.reader.count from List.length_ofFn]
    at side
  obtain ⟨rows, pairs, tagged, shear⟩ := side
  have regs {base : ℕ} {xs : List ℤ} (h : WordsAt u₀ base xs) (le : base+xs.length ≤ p) :
      WordsAt u base xs := fun i => (same _ (by omega)).trans (h i)
  refine ⟨u, ⟨?_, Edge.tableAt_iff_words.mpr orig.1, Edge.rowAt_iff_words.mpr orig.2.1,
      Edge.tableAt_iff_words.mpr orig.2.2⟩, ⟨(same _ (by omega)).trans src,
    (same _ (by omega)).trans sh, (same _ (by omega)).trans dest, regs rev (by simp; omega),
    regs tail (by simp; omega), rows, pairs, Draw.tagged_ofFn_iff.mpr
      (CenterRAM.coord_fields.mp tagged), shear⟩,
    fun i hi free => (same i hi).trans (low i free), ?_, ?_⟩
  · exact ⟨(same _ (by omega)).trans header.rows, (same _ (by omega)).trans header.stride,
      (same _ (by omega)).trans header.base, (same _ (by omega)).trans header.count,
      (same _ (by omega)).trans header.scale, (same _ (by omega)).trans header.precision,
      (same _ (by omega)).trans header.num, (same _ (by omega)).trans header.den⟩
  · intro i lo hi
    exact (top i (by rw [mem_rg]; omega)).trans
      ((mid i (by rw [mem_rg]; omega)).trans (stay i (by omega)))
  · intro i lo
    exact (top i (by rw [mem_rg]; omega)).trans
      ((mid i (by rw [mem_rg]; omega)).trans (stay i (by omega)))

#print axioms packed_input

end CVPRelease.ScaledWeights
