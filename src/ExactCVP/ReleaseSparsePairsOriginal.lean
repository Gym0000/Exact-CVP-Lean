import ExactCVP.ReleaseSparsePairsRun

/-! # Exact agreement with the original rational objective and stable list choice -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)

open CVPBase.Distance
open ScoreRAM (clearedX clearedV)

variable {s : LinftySVP.Algorithm.Memory} {D : Bases} {m n : ℕ}
  {h : Coeff n}

variable {A : Basis m n} {t : Fin m → ℚ} {c : ℕ} {Z : IntTable c n}
  {xs ys : List (Coeff n)}

theorem table_list {p : ℕ} (values : TableAt s p Z) : TableAt s p (List.ofFn Z).get := by
  intro i j
  let k : Fin c := ⟨i.val, by simpa using i.isLt⟩
  simpa only [List.get_eq_getElem, List.getElem_ofFn] using values k j

/-- The selected ID refers to the first occurrence in the original product,
and both the indirect source row and the physical copy contain that coefficient. -/
def First (D : Bases) (A : Basis m n) (t : Fin m → ℚ) (zs : List (Coeff n))
    (s : LinftySVP.Algorithm.Memory) : Prop :=
  ∃ i : ℕ, s 33 = (i : ℤ) ∧ s 220 = key A t (CleanList.choose A t zs) ∧
    s 50 = ((D.sums+i*n : ℕ) : ℤ) ∧ RowAt s (D.sums+i*n) (CleanList.choose A t zs) ∧
    zs[i]? = some (CleanList.choose A t zs) ∧
    ∀ j y, zs[j]? = some y → squared A t (CleanList.choose A t zs) ≤ squared A t y ∧
      (squared A t (CleanList.choose A t zs) = squared A t y → i ≤ j)

theorem Scanned.first (scan : Scanned D (clearedX A t) (clearedV A t) Z s) (pos : 0 < c) :
    RowAt s D.answer (CleanList.choose A t (List.ofFn Z)) ∧ First D A t (List.ofFn Z) s := by
  obtain ⟨i, best, idx, value, ptr, answer⟩ := scan.winner pos
  have chosen : CleanList.choose A t (List.ofFn Z) = Z i := by
    rw [CleanList.choose, ScoreRAM.best_pick best]
    rfl
  obtain ⟨z, atIndex, optimal⟩ := best.firstAt
  have eq : z = Z i := by simpa using atIndex.symm
  subst z
  rw [First, chosen]
  exact ⟨answer, i.val, idx, value, ptr, scan.sums i, atIndex, optimal⟩

theorem Scanned.choose (scan : Scanned D (clearedX A t) (clearedV A t) Z s) :
    RowAt s D.answer (CleanList.choose A t (List.ofFn Z)) := by
  by_cases pos : 0 < c
  · exact (scan.first pos).1
  · have eq : c = 0 := by omega
    have nil : List.ofFn Z = [] := List.length_eq_zero_iff.mp (List.length_ofFn.trans eq)
    rw [nil, CleanList.choose_nil]
    exact (scan.empty eq).1

theorem Scanned.list_scores (scan : Scanned D (clearedX A t) (clearedV A t) Z s) :
    RowAt s D.scores (ScoreRAM.scores (clearedX A t) (clearedV A t) (List.ofFn Z).get) := by
  intro i
  let k : Fin c := ⟨i.val, by simpa using i.isLt⟩
  simpa only [ScoreRAM.scores, List.get_eq_getElem, List.getElem_ofFn] using scan.scores k

/-- Canonical clearing is performed outside the text. The inputs below
contain the cleared matrix and target. The program computes every sum row and key. -/
abbrev Resident (D : Bases) (A : Basis m n) (t : Fin m → ℚ)
    (xs ys : List (Coeff n)) (h : Coeff n) :=
  Input D (clearedX A t) (clearedV A t) xs.get ys.get h

/-- Both list and physical table contracts. The count in 215 distinguishes
the empty response from a genuine minimizing row of index zero. -/
structure Result (D : Bases) (A : Basis m n) (t : Fin m → ℚ) (xs ys : List (Coeff n))
    (h : Coeff n) (s : LinftySVP.Algorithm.Memory) : Prop where
  integer : Searched D (clearedX A t) (clearedV A t) xs.get ys.get h s
  sums : TableAt s D.sums (Orient.pairSums h xs ys).get
  scores : ScoreRAM.OriginalScores D.scores A t (Orient.pairSums h xs ys).get s
  keys : WordsAt s D.scores ((Orient.pairSums h xs ys).map (key A t))
  answer : RowAt s D.answer (CleanList.choose A t (Orient.pairSums h xs ys))
  first : 0 < xs.length * ys.length → First D A t (Orient.pairSums h xs ys) s
  empty : xs.length * ys.length = 0 → RowAt s D.answer (0 : Coeff n) ∧ s 33 = 0 ∧ s 220 = 0

theorem result_of_integer (r : Searched D (clearedX A t) (clearedV A t) xs.get ys.get h s) :
    Result D A t xs ys h s := by
  refine ⟨r, ?_, ?_, ?_, ?_, ?_, r.scan.empty⟩ <;> rw [← rows_list]
  · exact table_list r.scan.sums
  · exact ScoreRAM.original_scores r.scan.list_scores
  · exact ScoreRAM.list_words r.scan.list_scores
  · exact r.scan.choose
  · exact fun pos => (r.scan.first pos).2

theorem Result.endpoints (r : Result D A t xs ys h s) :
    s 215 = ((xs.length * ys.length : ℕ) : ℤ) ∧
    s 28 = ((D.sums + xs.length * ys.length * n : ℕ) : ℤ) ∧
    s 31 = ((D.scores + xs.length * ys.length : ℕ) : ℤ) ∧
    s 53 = ((D.answer + n : ℕ) : ℤ) ∧ s 41 = 0 ∧ s 52 = (n : ℤ) ∧ s ctl = 1 :=
  ⟨r.integer.count, r.integer.scan.sumEnd, r.integer.scan.scoreEnd, r.integer.scan.cursor.dest,
    r.integer.scan.cursor.count, r.integer.scan.cursor.index, r.integer.scan.control⟩

theorem Result.scaled (r : Result D A t xs ys h s)
    (i : Fin (Orient.pairSums h xs ys).length) :
    (s (D.scores+i.val) : ℚ) = (denominator A t : ℚ)^2 *
      squared A t ((Orient.pairSums h xs ys).get i) := by
  rw [r.scores.keys i, key_eq]

/-- A refinement of the already chosen sparse branch. The inclusive
threshold is a hypothesis here and is not re-executed by the RAM. -/
theorem Result.orient {F : Type → Type} [Monad F] {w : Fin n → Bool}
    (r : Result D A t xs ys (ActualTags.bitLift w) s)
    (c : CVP.Parameters.Schedule) (bits : ∀ l, F (Fin l → Bool))
    (draw : DenseCoeff.Interpreter n F)
    (small : xs.length * ys.length * 2 ^ CVP.Parameters.hot c n ≤ 2 ^ n) :
    Orient.program c A t w xs ys bits draw = pure (Edge.rowView s D.answer n) := by
  rw [Orient.program_sparse A t c w bits draw small]
  exact congrArg pure (funext r.answer).symm

#print axioms Scanned.first
#print axioms result_of_integer
#print axioms Result.scaled
#print axioms Result.orient

end CVPRelease.SparsePairs
