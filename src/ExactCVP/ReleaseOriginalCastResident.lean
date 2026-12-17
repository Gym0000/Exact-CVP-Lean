import ExactCVP.ReleaseOriginalCastStage

/-!
# Original-rank arrays and a witness for the entry convention

A client can use disjoint or overlapping sources subject to the stated
word equalities. For a witness, concatenate the three existing encodings
above the finite support of an arbitrary caller memory.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Memory State)
open LinftySVP.Algorithm.Structured (SameOutside)
open Spec (Basis)
open SpineLaw (Rows rank)
open PickScan (Fraction)
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {m n d a f g ch G : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}
    {C : Rows (rank B q)} {s u : State} {v : Memory} {hd : 15*d ≤ n} {xs : Rows n}

/-- The same word arrays can be reused immediately on return. -/
theorem Output.resident (out : Output hd B t q a f C s xs u)
    (h : Input B t q d a f g ch G C s) :
    GramRAM.Packed u.mem g (GramScale.columns B t) (GramScale.rhs B t) ∧
    CacheRAM.Materialized G (LevelReuse.prepare B t) u.mem ∧
    Edge.TableAt u.mem ch C.get := by
  refine ⟨?_,SpineRAM.cache_keep h.cells ?_,?_⟩
  · intro j hj i
    have mem := Edge.row_mem g (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1)) i
    obtain ⟨lo,hi⟩ := mem_rg.mp mem
    exact (out.prior _ (h.layout.colsHigh.le.trans lo) (hi.trans_le h.layout.colsEnd)).trans
      (h.packed j hj i)
  · intro i lo hi
    exact out.prior i (h.cacheHigh.le.trans lo) (hi.trans_le h.cacheEnd)
  · intro i j
    obtain ⟨lo,hi⟩ := mem_rg.mp (Edge.row_mem ch i j)
    exact (out.prior _ (h.layout.childHigh.trans_le lo) (hi.trans_le h.layout.childEnd)).trans
      (h.rows i j)

def columnWords (B : Basis m n) (t : Fin m → ℚ) :=
  zm (Matrix.of (GramScale.columns B t)) ++ vw (GramScale.rhs B t)

theorem column_length (B : Basis m n) (t : Fin m → ℚ) :
    (columnWords B t).length = (n+1)*m := by
  rw [columnWords,List.length_append,ShearRAM.matrix_length,vw,List.length_ofFn,Nat.succ_mul]

theorem column_iff :
    WordsAt v g (columnWords B t) ↔
      GramRAM.Packed v g (GramScale.columns B t) (GramScale.rhs B t) := by
  rw [columnWords,ShearRAM.words_append,ShearRAM.matrix_length,GramRAM.packed_iff,
    Edge.tableAt_iff_words,Edge.rowAt_iff_words,vw]

def bank (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (C : Rows (rank B q)) :=
  columnWords B t ++ (CacheRAM.words (LevelReuse.prepare B t) ++ cw C)

theorem bank_length (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (C : Rows (rank B q)) :
    (bank B t q C).length = (n+1)*m + (CacheRAM.cells n + C.length * rank B q) := by
  rw [bank,List.length_append,List.length_append,column_length,CacheRAM.words_length,
    AppendRoots.cw_size]

theorem bank_read (words : WordsAt v g (bank B t q C)) :
    let G := g + (n+1)*m
    let ch := G + CacheRAM.cells n
    GramRAM.Packed v g (GramScale.columns B t) (GramScale.rhs B t) ∧
      CacheRAM.Materialized G (LevelReuse.prepare B t) v ∧ Edge.TableAt v ch C.get := by
  rw [bank,ShearRAM.words_append,column_length,ShearRAM.words_append,CacheRAM.words_length] at words
  exact ⟨column_iff.mp words.1,ChartPack.of_flat (GramRebase.original B t).pos words.2.1,
    (PeelRAM.words_iff ..).mp words.2.2⟩

/-- Memory witness alone. The starting memory may have arbitrary registers,
spills and data at any addresses. No clearing step is used. -/
private theorem install_words (old : Memory) (g : ℕ) (ws : List ℤ) :
    ∃ v, WordsAt v g ws ∧ SameOutside (rg g ws.length) old v := by
  induction ws generalizing g with
  | nil => exact ⟨old,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨w,rows,keep⟩ := ih (g+1)
    refine ⟨w.update g x,wordsAt_cons.mpr ⟨by simp,?_⟩,?_⟩
    · intro i
      rw [Finsupp.update_apply,ite_eq_right (by omega : g+1+i.val ≠ g)]
      exact rows i
    · intro i hi
      rw [mem_rg,List.length_cons] at hi
      rw [Finsupp.update_apply,ite_eq_right (by omega : i ≠ g)]
      exact keep _ (by rw [mem_rg]; omega)

/-- In this witness all other low words are exactly those of the caller. -/
def register (old : Memory) (m n d a i f g ch G N k : ℕ) (D : ℤ) (p : Fraction) : ℕ → ℤ
  | 140 => n
  | 141 => n
  | 142 => d
  | 143 => a
  | 144 => i
  | 145 => 4
  | 146 => f
  | 147 => 0
  | 160 => m
  | 167 => ch
  | 168 => N
  | 171 => p.num
  | 172 => p.den
  | 174 => k
  | 180 => g
  | 181 => D
  | 184 => G
  | j => old j

private theorem low_image (old : Memory) (r : ℕ → ℤ) :
    ∃ w : Memory, (∀ i < 257, w i = r i) ∧ ∀ i ≥ 257, w i = old i := by
  let val (i : ℕ) := if i < 257 then r i else old i
  have cover : ∀ i, val i ≠ 0 → i ∈ Finset.range 257 ∪ old.support := by
    intro i nz
    rw [Finset.mem_union,Finset.mem_range,Finsupp.mem_support_iff]
    by_cases hi : i < 257
    · exact Or.inl hi
    · exact Or.inr (by simpa only [val,ite_eq_right hi] using nz)
  exact ⟨Finsupp.onFinset _ val cover,fun _ hi => ite_eq_left hi,
    fun _ hi => ite_eq_right (not_lt.mpr hi)⟩

def above (old : Memory) := 265 + old.support.sup id

theorem above_clean (old : Memory) : Guest.Clean (above old) old := by
  intro i hi
  by_contra nz
  have le : i ≤ old.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr nz)
  unfold above at hi
  omega

/-- Realize the complete descriptor and arrays using any unreduced positive
pair. The input image itself is a witness, outside the measured call. -/
theorem realize (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (d a : ℕ)
    (C : Rows (rank B q)) (p : Fraction) (num : 0 < p.num) (den : 0 < p.den)
    (value : (p.num:ℚ)/p.den = q) (old : Memory) (pc time peak : ℕ) :
    let g := above old
    let G := g + (n+1)*m
    let ch := G + CacheRAM.cells n
    let f := ch + C.length*rank B q
    ∃ v : Memory, Input B t q d a f g ch G C ⟨pc,v,false,time,peak⟩ ∧
      v 148 = old 148 ∧ (∀ i, 257 ≤ i → i < g → v i = old i) ∧
      WordsAt v g (bank B t q C) := by
  intro g G ch f
  have hg : 265 ≤ g := Nat.le_add_right ..
  have hG : g ≤ G := Nat.le_add_right ..
  have hc : G ≤ ch := Nat.le_add_right ..
  have hf : ch ≤ f := Nat.le_add_right ..
  let z := Projector.step B q n
  let r := register old m n d a z.index f g ch G C.length z.cut.val (Twice.inputDen B t) p
  obtain ⟨w,low,high⟩ := low_image old r
  obtain ⟨v,words,frame⟩ := install_words w g (bank B t q C)
  have regs (i : ℕ) (hi : i < 257) : v i = r i :=
    (frame i (by rw [mem_rg]; omega)).trans (low i hi)
  obtain ⟨cols,cache,rows⟩ := bank_read words
  have endp : g + (bank B t q C).length = f := by
    rw [bank_length]
    simp only [f,ch,G,Nat.add_assoc]
  have tail : Guest.Clean f v := by
    intro i hi
    exact (frame i (by rw [mem_rg]; omega)).trans
      ((high i (by omega)).trans (above_clean old i (show g ≤ i by omega)))
  refine ⟨v,?_,regs 148 (by decide),?_,words⟩
  · have argsAt : ForestArgs.Input (args B q d a f) v :=
      ⟨regs 140 (by decide),regs 141 (by decide),regs 142 (by decide),regs 143 (by decide),
       regs 144 (by decide),regs 145 (by decide),regs 146 (by decide),regs 147 (by decide)⟩
    have u : v 171 = p.num := regs 171 (by decide)
    have w' : v 172 = p.den := regs 172 (by decide)
    refine ⟨rfl,(descriptor_iff ..).mpr argsAt,regs 160 (by decide),regs 167 (by decide),
      regs 168 (by decide),num.trans_eq u.symm,den.trans_eq w'.symm,?_,regs 174 (by decide),
      regs 180 (by decide),(regs 181 (by decide)).trans cache.den.symm,regs 184 (by decide),
      by omega,by omega,⟨by omega,by omega,hc.trans hf,le_rfl⟩,cols,cache,rows,tail⟩
    change (v 171:ℚ)/v 172 = q
    rw [u,w',value]
  · intro i lo hi
    exact (frame _ (by rw [mem_rg]; omega)).trans (high i lo)

#print axioms Output.resident
#print axioms bank_read
#print axioms realize
end CVPRelease.OriginalCast
