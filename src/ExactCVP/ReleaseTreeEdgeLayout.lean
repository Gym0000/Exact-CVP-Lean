import ExactCVP.ReleaseTreeEdgeRead

/-! # A possible caller layout

All permanent sources are contiguous starting at the caller's matrix.
The vector, the coin tape and the marks follow them. The entry theorem
also works for other layouts satisfying its separation conditions.
-/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

open EndLeaf (Request)
variable {a : Args} {m v : Memory}

def packed (q : Request d r D c) (a : Args) (k H Y pc : ℕ) : Job d r D c :=
  let n := 15*d+r
  let rows := a.mat+15*d*r
  let qs := rows+c*(2+2*n)
  let sums := qs+2*c
  let table := sums+q.xs.length
  let shear := table+q.xs.length*(n-c)
  let vec := shear+n*n
  let tape := vec+n
  ⟨q,⟨sums,table,tape,vec,rows,qs⟩,shear,tape+q.reader.count,k,H,Y,pc⟩

theorem packed_layout (q : Request d r D c) (high : 256 < a.mat) (k H Y pc : ℕ) :
    let J := packed q a k H Y pc
    J.Layout ∧ Layout J a := by
  intro J
  have := q.pos
  refine ⟨⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,high,?_⟩
  · constructor
    all_goals simp only [J,packed,q.length,show q.base.leaf.xs = q.xs from rfl]
    all_goals first | omega | (apply apart_disjoint; unfold apart; omega)
  · constructor
    all_goals simp only [J,packed,q.length,show q.base.leaf.xs = q.xs from rfl]
    all_goals first | omega | (apply apart_disjoint; unfold apart; omega)
  all_goals simp only [J,packed,floorAddr]
  all_goals first | omega | (apply apart_disjoint; unfold apart; omega)

theorem packed_valid (q : Request d r D c) (high : 256 < a.mat) (k H Y pc : ℕ)
    (pos : 0 < q.Q) (orig : 0 < q.nOrig) (small : q.base.leaf.Small Y)
    (fields : PickRow.Chart q.base.leaf H) :
    (packed q a k H Y pc).Valid :=
  ⟨(packed_layout q high k H Y pc).1,pos,orig,small,fields⟩

/-- A witness for the caller's low inputs. Unspecified cells retain their
old contents. This function does not occur in the program. -/
private def field (J : Job d r D c) (a : Args) (old : Memory) : ℕ → ℤ
  | 100 => J.k
  | 160 => d
  | 161 => r
  | 162 => a.j
  | 163 => a.mat
  | 164 => a.B
  | 165 => a.prior
  | 166 => a.acc
  | 167 => a.remaining
  | 200 => J.a.src
  | 201 => J.q.reader.count
  | 210 => J.a.sums
  | 211 => J.q.xs.length
  | 212 => (J.q.base.leaf.p+2 : ℕ)
  | 213 => J.a.src
  | 214 => 0
  | 217 => J.a.table
  | 218 => J.p
  | 219 => J.dst
  | 248 => (15*d+r : ℕ)
  | 249 => J.a.rows
  | 250 => J.a.vec
  | 251 => c
  | 252 => J.a.qs
  | 254 => ScalarBounds.tapeBound J.q.base.leaf.w J.q.base.leaf.p
  | 255 => J.q.base.leaf.p
  | i => old i

private theorem from_sources (h : LeafBatch.Sources J m) (raw : Raw J a m)
    (high : 256 < a.mat) (b : J.Layout) :
    ∃ v, Input J a v ∧ ∀ i, 256 < i → v i = m i := by
  let v : Memory := Finsupp.onFinset (Finset.range 257 ∪ m.support)
    (fun i => if i ≤ 256 then field J a m i else m i) (by
      intro i hi
      split at hi
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hi))
  have keep (i : ℕ) (hi : 256 < i) : v i = m i := ite_eq_right hi.not_ge
  have arr {i : ℕ} {xs : List ℤ} (hi : 256 < i) (w : WordsAt m i xs) : WordsAt v i xs :=
    fun j => (keep _ (by omega)).trans (w j)
  have low := b.first.reader
  refine ⟨v,⟨⟨rfl,⟨⟨rfl,rfl⟩,⟨?_,rfl,?_,?_,?_,arr low.tableHigh h.records,
    arr low.rowsHigh h.rows,arr low.qsHigh h.pairs⟩,arr b.first.matrixHigh h.matrix,
    rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩,keep⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]; exact ⟨rfl,rfl⟩
  · exact fun i => (keep _ (low.sumsHigh.trans_le (Nat.le_add_right ..))).trans (h.sums i)
  · exact fun i k => (keep _ (by omega)).trans (raw i k)

private theorem store (m : Memory) (p : ℕ) (xs : List ℤ) :
    ∃ v, WordsAt v p xs ∧ SameOutside (rg p xs.length) m v := by
  induction xs generalizing p with
  | nil => exact ⟨m,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨u,data,fr⟩ := ih (p+1)
    refine ⟨u.update p x,wordsAt_cons.mpr ⟨by simp,?_⟩,?_⟩
    · intro j
      rw [Finsupp.update_apply,ite_eq_right (show p+1+j.val ≠ p by omega)]
      exact data j
    · intro i hi
      rw [mem_rg,List.length_cons] at hi
      rw [Finsupp.update_apply,ite_eq_right (show i ≠ p by omega)]
      exact fr _ (by rw [mem_rg]; omega)

/-- Joint satisfiability for arbitrary old high data. In particular no
tape, temporary vector, mark, path or output cell is initialized. -/
theorem packed_input (q : Request d r D c) (high : 256 < a.mat) (k H Y pc : ℕ) (old : Memory) :
    let J := packed q a k H Y pc
    ∃ m, Input J a m ∧ ∀ i, 256 < i → (i < a.mat ∨ floorAddr J ≤ i) → m i = old i := by
  intro J
  let X := fun i j => ((q.M i j).val : ℤ)
  let x := q.base.leaf
  let sum := fun i => (Weights.cumulative (Suffix.lookup x.tab) i : ℤ)
  let data := zm (Matrix.of X) ++ (x.problem.rows ++ (x.problem.widths ++
    (vw sum ++ (q.xs.flatMap vw ++ zm (Shear.T q.M q.J)))))
  obtain ⟨u,w,fr⟩ := store old a.mat data
  have n : (vw sum).length = q.xs.length := List.length_ofFn
  have endAt : a.mat+data.length = floorAddr J := by
    simp only [data,List.length_append,ShearRAM.matrix_length,x.problem.rows_length,
      x.problem.widths_length,n,PickRow.flat_length,floorAddr,J,packed]
    omega
  simp only [data,ReverseRAM.array_append,ShearRAM.matrix_length,x.problem.rows_length,
    x.problem.widths_length,n,PickRow.flat_length] at w
  obtain ⟨raw,rows,pairs,cum,records,mat⟩ := w
  have ready : LeafBatch.Sources J u :=
    ⟨(PickRow.cumulative_iff _).mpr (CenterRAM.coord_fields.mp cum),records,rows,pairs,mat⟩
  obtain ⟨v,input,keep⟩ := from_sources ready (a := a) (Edge.tableAt_iff_words.mpr raw)
    high (packed_layout q high k H Y pc).1
  exact ⟨v,input,fun i hi lo => (keep i hi).trans (fr i (by rw [mem_rg]; omega))⟩

#print axioms packed
#print axioms packed_layout
#print axioms packed_valid
#print axioms packed_input

end CVPRelease.TreeEdge
