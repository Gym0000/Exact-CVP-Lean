import ExactCVP.ReleaseQueryRAMLoop

/-! # Exact physical basis fields for the complete query -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

theorem flat_order (A : Basis m n) : List.ofFn (flat A) = Spec.rows A := by
  rw [List.ofFn_mul]
  unfold Spec.rows
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  exact congrArg₂ A (congrArg Prod.fst (DenomRAM.offset_pair i j))
    (congrArg Prod.snd (DenomRAM.offset_pair i j))

theorem pairs_words {v : Fin k → ℚ} (h : ∀ i, PairAt s (p+2*i.val) (v i)) :
    WordsAt s p (Spec.fractions (List.ofFn v)) := by
  induction k generalizing p with
  | zero => simp only [List.ofFn_zero]; exact wordsAt_nil _ _
  | succ k ih =>
    rw [List.ofFn_succ, Wire.fractions_cons, wordsAt_cons, wordsAt_cons]
    refine ⟨(h 0).1, (h 0).2, ih ?_⟩
    intro i
    have hi := h i.succ
    rw [Fin.val_succ, show p+2*(i.val+1) = p+1+1+2*i.val by omega] at hi
    exact hi

theorem Filling.fields (h : Filling p q r e X D A 0 s) : WordsAt s r (Spec.basisFields A) := by
  change WordsAt s r ((m : ℤ) :: (n : ℤ) :: Spec.fractions (Spec.rows A))
  rw [wordsAt_cons, wordsAt_cons, ← flat_order]
  exact ⟨h.header.rows, h.header.cols, pairs_words (fun i => h.done i (Nat.zero_le _))⟩

/-- Both the list and the indexed view refer to the same final memory. -/
structure Output (r w : ℕ) (A : Basis m n) (s : Memory) : Prop where
  fields : WordsAt s r (Spec.basisFields A)
  rows : s r = (m : ℤ)
  cols : s (r+1) = (n : ℤ)
  pairs : ∀ i j, PairAt s (slot r (i.val*n+j.val)) (A i j)
  fits : OutStream.Widths (Spec.basisFields A) (width m n w)

theorem Output.ofWords (fields : WordsAt s r (Spec.basisFields A))
    (fits : OutStream.Widths (Spec.basisFields A) (width m n w)) : Output r w A s := by
  have t : WordsAt s r ((m : ℤ) :: (n : ℤ) :: Spec.fractions (Spec.rows A)) := fields
  rw [wordsAt_cons, wordsAt_cons] at t
  exact ⟨fields, t.1, t.2.1, CVPRelease.Input.matrix_pair A t.2.2, fits⟩

theorem Output.bound (h : Output r w A s) (i : ℕ) (hi : i < count m n) :
    bits (s (r+i)) ≤ width m n w := by
  have lt : i < (Spec.basisFields A).length := by rw [Wire.basisFields_length]; exact hi
  rw [wordsAt_get h.fields i lt]
  exact h.fits _ (List.getElem_mem lt)

/-- The generic contract, with signed X, arbitrary positive e and signed D. -/
theorem query_run (lay : Layout W p q r m n) (inp : Input p q r e X D s)
    (rep : Represents X e A) (bound : Bounds w e X D) (hw : width m n w ≤ W.width) :
    Runs W queryText s (ticks m n w) (writes r m n)
      (fun u => Output r w (Rect.computeQuery A D) u ∧ Input p q r e X D u) := by
  apply (loop_run lay inp rep bound hw).result
  exact fun _ _ h => ⟨Output.ofWords h.fields (bound.fields rep), h.input⟩

/-- The list ABI uses exactly the two row-major arrays at entry and returns
both arrays unchanged along with the complete normalized field list. -/
theorem words_run (lay : Layout W p q r m n) (args : Args p q r m n e s)
    (left : WordsAt s p (Spec.rows X)) (right : WordsAt s q (Spec.rows D))
    (rep : Represents X e A) (bound : Bounds w e X D) (hw : width m n w ≤ W.width) :
    Runs W queryText s (ticks m n w) (writes r m n)
      (fun u => WordsAt u r (Spec.basisFields (Rect.computeQuery A D)) ∧
        Args p q r m n e u ∧ WordsAt u p (Spec.rows X) ∧ WordsAt u q (Spec.rows D)) := by
  apply (query_run lay (input_iff.mpr ⟨args,left,right⟩) rep bound hw).result
  exact fun _ _ h => ⟨h.1.fields, input_iff.mp h.2⟩

#print axioms query_run
#print axioms words_run

end CVPRelease.QueryRAM
