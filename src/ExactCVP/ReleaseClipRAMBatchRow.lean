import ExactCVP.ReleaseClipRAMBatchState

/-! # Select one raw row and clip it without touching any other row -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
variable {l k : ℕ} {Z : IntTable l n}

theorem select_exact (i : Fin l) (lay : BatchLayout W p q r m n l)
    (h : Progress p q r u e A X Z (i.val+1) s) (wl : l.size ≤ (W.env 0).width) :
    ∃ a, Traced W (block selectOps) s a 3 {214,223} [none,none,none] ∧
      a 223 = (i.val : ℤ) ∧ a 214 = ((r+i.val*n : ℕ) : ℤ) := by
  have room := lay.room
  have last := (lay.row i).zEnd
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := (Nat.size_le_size i.isLt.le).trans wl
  have wk : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact (Nat.size_le_size i.isLt).trans wl
  have wo : bits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W selectOps s := by
    simp [selectOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.base.table, h.base.cols, h.count, h.one,
      one, wr, wn, wi, wk, wo]
    omega
  have written : writesIn {214,223} selectOps s := by
    simp [selectOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ⟨ExactRun.ofBlock _ safe written, rfl, ?_⟩, ?_, ?_⟩
  · apply Observed.ops _ (by simp [selectOps, Named.Op.lower])
    simp [selectOps, blockLog, Named.Op.lower, instruction, indirect]
  all_goals simp [selectOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.count, h.one, h.base.table, h.base.cols]

theorem select_sub (q r m n l : ℕ) :
    ({214,223} : Finset ℕ) ⊆ batchWrites q r m n l := by
  intro a ha
  rw [Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_batch]
  omega

theorem apply_sub (q r m n : ℕ) (i : Fin l) :
    applyWrites (r+i.val*n) n ⊆ batchWrites q r m n l := by
  intro a ha
  rw [mem_apply] at ha
  rw [mem_batch]
  have := Edge.row_end i n
  omega

theorem selected (i : Fin l) (lay : BatchLayout W p q r m n l)
    (h : Progress p q r u e A X Z (i.val+1) s) (fr : SameOutside {214,223} s y)
    (ptr : y 214 = ((r+i.val*n : ℕ) : ℤ)) :
    Input p q (r+i.val*n) u e X (Z i) y ∧ Initialized q m u e y := by
  have := lay.zHigh
  have := lay.vHigh
  have base := h.base.keep lay (fr.mono (select_sub ..))
  refine ⟨⟨⟨⟨base.rows, base.cols, base.matrix, base.target, ptr⟩, base.scale, base.exponent⟩,
    base.xs, ?_⟩, ?_, (fr 221 (by decide)).trans h.init.limit⟩
  · have row := h.data i
    rw [ite_eq_left (Nat.lt_succ_self _)] at row
    exact fun j => (fr _ (by rw [Finset.mem_insert, Finset.mem_singleton]; omega)).trans (row j)
  · exact fun j => (fr _ (by rw [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      (h.init.target j)

theorem other_row (i j : Fin l) (ne : j ≠ i) (high : 258 ≤ r)
    (fr : SameOutside ({214,223} ∪ applyWrites (r+i.val*n) n) s y) (a : Fin n) :
    y (r+j.val*n+a.val) = s (r+j.val*n+a.val) := by
  have loc : r+j.val*n+a.val ∈ rg (r+j.val*n) n := mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩
  have no := Finset.disjoint_left.mp (row_apart ne r n) loc
  rw [mem_rg] at no
  exact fr _ (by rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_apply]; omega)

theorem batch_step (i : Fin l) (lay : BatchLayout W p q r m n l)
    (h : Progress p q r u e A X Z (i.val+1) s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : FitsTable w Z) (he : bits e ≤ w)
    (wide : batchWidth w m n u l ≤ (W.env 0).width) :
    ∃ a, Traced W batchBody s a (3 + applyTicks m n (Moves.inside A u (Z i)))
      (batchWrites q r m n l) (rowLog p q r u A X Z i) ∧ Progress p q r u e A X Z i.val a := by
  obtain ⟨wc, wl⟩ := max_le_iff.mp wide
  obtain ⟨b, addr, count, ptr⟩ := select_exact i lay h wl
  obtain ⟨input, init⟩ := selected i lay h addr.frame ptr
  obtain ⟨a, call, out⟩ := apply_exact (lay.row i) input scaled hx (hz i) he wc init
  have path := (addr.enlarge (select_sub q r m n l)).seq (call.enlarge (apply_sub q r m n i))
  have fr : SameOutside ({214,223} ∪ applyWrites (r+i.val*n) n) s a :=
    (addr.frame.mono Finset.subset_union_left).trans (call.frame.mono Finset.subset_union_right)
  have high := lay.zHigh
  refine ⟨a, path, h.base.keep lay path.frame, out.init, ?_, ?_, ?_⟩
  · exact (fr 224 (by rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_apply]
                      omega)).trans h.one
  · exact (call.frame 223 (by rw [mem_apply]; omega)).trans count
  · intro j
    by_cases eq : j = i
    · subst j
      rw [ite_eq_right (Nat.lt_irrefl _)]
      exact out.output
    · have old := h.data j
      simp only [show j.val < i.val+1 ↔ j.val < i.val by omega] at old
      exact fun a => (other_row i j eq high fr a).trans (old a)

#print axioms batch_step
#print axioms select_exact
#print axioms other_row
#print axioms selected
#print axioms select_sub
#print axioms apply_sub

end CVPRelease.ClipRAM
