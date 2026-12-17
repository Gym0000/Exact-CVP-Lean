import ExactCVP.ReleaseTinyChooseRun

/-!
# From the selected ID to the actual winning coefficient row

The address statements use the contents of 202 and 204 on return. With
zero columns the coefficient interval is empty and its base may coincide
with the score base. No word is read through that zero-length row.
-/

namespace CVPRelease.TinyChoose

open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main (Window Window.env)
open RSA.RAM.Lib
open Split (IntTable)
open Spec (Basis)
open Edge (RowAt TableAt ExactRun)
open CVPBase.Distance (squared)
open CVPBase.Selection (FirstAt)
open MixedRadix (leaves best)
open Tiny (table leafCount)

variable {m n k p q a out w : ℕ} {s b : LinftySVP.Algorithm.Memory} {W : Window}
  {A : Basis m n} {t : Fin m → ℚ} {e : ℤ}
  {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n}

/-- The flat signed coefficient tape and the row-indexed assertion agree
also for the singleton list of empty rows. -/
theorem coeff_iff_words (order : Ordered A t Z) :
    TableAt s a Z ↔ WordsAt s a (cw (leaves A t (table A))) := by
  rw [Edge.tableAt_iff_words, ← order]
  simp only [zm, cw, vw, List.flatMap_def, List.map_ofFn, Function.comp_def]
  rfl

/-- The first minimizing position and the resident row it designates.
Every cached value is an exact scaled squared distance. -/
structure Result (p q a out w : ℕ) (A : Basis m n) (t : Fin m → ℚ) (e : ℤ)
    (X : IntTable m n) (y : Fin m → ℤ) (Z : IntTable k n)
    (s b : LinftySVP.Algorithm.Memory) : Prop extends Physical p q a out w X y Z b where
  keep : Preserved out k s b
  layout : Layout p q a out m n k
  order : Ordered A t Z
  scale : Scaled A t X y e
  id : b 33 = (index A t : ℤ)
  value : b 220 = ScoreRAM.score X y (best A t (table A))
  ptr : b 202 = ((a + index A t * n : ℕ) : ℤ)
  selected : RowAt b (b 202).toNat (best A t (table A))
  first : FirstAt (squared A t) (leaves A t (table A)) (b 33).toNat
  scaled : ∀ i : Fin k, (b (out+i.val) : ℚ) = (e : ℚ)^2 * squared A t (Z i)

theorem result_of_physical (scale : Scaled A t X y e) (order : Ordered A t Z)
    (l : Layout p q a out m n k) (fr : SameOutside (writes out k) s b)
    (r : Physical p q a out w X y Z b) : Result p q a out w A t e X y Z s b := by
  obtain ⟨i, win, id, val, ptr, row⟩ := r.winner
  obtain ⟨hi, hz⟩ := identify scale order win
  rw [hi] at id ptr
  rw [ScoreRAM.scores, hz] at val
  refine ⟨r, preserved l.high fr, l, order, scale, id, val, ptr, ?_, ?_, ?_⟩
  · rw [ptr, Int.toNat_natCast, ← hi, ← hz]
    exact row
  · rw [id, Int.toNat_natCast]
    exact index_first A t
  · intro j
    rw [r.cache j]
    exact scale.score _

theorem exact_result (scale : Scaled A t X y e) (order : Ordered A t Z)
    (l : Layout p q a out m n k) (top : out+k ≤ W.hi)
    (h : Handoff p q a out X y Z s) (hw : measured s p q a m n k ≤ w)
    (wide : ScoreRAM.scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ b, ExactRun W text s b (ticks m n k) (writes out k) ∧ Result p q a out w A t e X y Z s b := by
  obtain ⟨b, path, r⟩ := physical_exact order.positive l top h hw wide
  exact ⟨b, path, result_of_physical scale order l path.frame r⟩

namespace Result

variable (r : Result p q a out w A t e X y Z s b)
include r

theorem read : Edge.rowView b (b 202).toNat n = best A t (table A) := funext r.selected

theorem words : WordsAt b a (cw (leaves A t (table A))) :=
  (coeff_iff_words r.order).mp r.input.coeff

/-- Both published pointers, the whole row span, and the matching score
slot are located using only the return registers and the original layout. -/
theorem address :
    (b 33).toNat < k ∧ (b 202).toNat = a + (b 33).toNat*n ∧
    258 ≤ a ∧ a ≤ (b 202).toNat ∧ (b 202).toNat+n ≤ a+k*n ∧ a+k*n ≤ out ∧
    out+(b 33).toNat < (b 204).toNat ∧ (b 204).toNat = out+k ∧
    b (out+(b 33).toNat) = b 220 := by
  obtain ⟨i, _, id, val, ptr, _⟩ := r.winner
  rw [id, ptr, r.free, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  refine ⟨i.isLt, rfl, r.layout.coeffHigh, Nat.le_add_right .., ?_, r.layout.coeffEnd,
    Nat.add_lt_add_left i.isLt out, rfl, (r.cache i).trans val.symm⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Edge.row_end i n) a

theorem cells (j : Fin n) :
    a ≤ (b 202).toNat + j.val ∧ (b 202).toNat + j.val < out ∧
      b ((b 202).toNat + j.val) = best A t (table A) j := by
  obtain ⟨_, _, _, lo, hi, cap, _⟩ := r.address
  exact ⟨by omega, by omega, r.selected j⟩

theorem comparison (i j : Fin k) :
    (b (out+i.val) ≤ b (out+j.val) ↔ squared A t (Z i) ≤ squared A t (Z j)) ∧
    (b (out+i.val) < b (out+j.val) ↔ squared A t (Z i) < squared A t (Z j)) ∧
    (b (out+i.val) = b (out+j.val) ↔ squared A t (Z i) = squared A t (Z j)) := by
  rw [r.cache i, r.cache j]
  exact ⟨r.scale.le _ _, r.scale.lt _ _, r.scale.eq _ _⟩

theorem minimum (j : Fin k) :
    b 220 ≤ b (out+j.val) ∧ (b 220 = b (out+j.val) → (b 33).toNat ≤ j.val) ∧
    (j.val < (b 33).toNat → b 220 < b (out+j.val)) := by
  obtain ⟨i, win, id, val, _⟩ := r.winner
  rw [id, val, r.cache j, Int.toNat_natCast]
  exact ⟨win.minimal j j.isLt, win.first j j.isLt,
    fun earlier => lt_of_le_of_ne (win.minimal j j.isLt)
      fun tie => earlier.not_ge (win.first j j.isLt tie)⟩

theorem all_tied (same : ∀ i j : Fin k, b (out+i.val) = b (out+j.val)) :
    b 33 = 0 ∧ b 202 = (a : ℤ) ∧ RowAt b a (best A t (table A)) := by
  obtain ⟨i, win, id, _, ptr, _⟩ := r.winner
  have zero := constant_first win (fun j v =>
    (r.cache j).symm.trans ((same j v).trans (r.cache v)))
  simp only [zero, Nat.cast_zero, Nat.zero_mul, Nat.add_zero] at id ptr
  exact ⟨id, ptr, by simpa only [ptr, Int.toNat_natCast] using r.selected⟩

end Result

#print axioms coeff_iff_words
#print axioms result_of_physical
#print axioms exact_result
#print axioms Result.read
#print axioms Result.words
#print axioms Result.address
#print axioms Result.cells
#print axioms Result.comparison
#print axioms Result.minimum
#print axioms Result.all_tied

end CVPRelease.TinyChoose
