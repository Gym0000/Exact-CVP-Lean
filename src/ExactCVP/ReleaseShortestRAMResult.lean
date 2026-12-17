import ExactCVP.ReleaseShortestRAMPublish

/-! The output contract includes both numeric and physical interpretations
of the winning ID. The score cache is available unchanged. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open Spec (Basis Coeff)
open SVPBoost (Tape)

variable {W : Window} {s y : LinftySVP.Algorithm.Memory} {m n p q a out w : ℕ} {e : ℚ}
  {X : IntTable m n} {xs : Tape n} {Q : Basis m n} {pos : 0 < n}

/-- All indirect operations from entry to return. -/
noncomputable def accessLog (p q a out : ℕ) (X : IntTable m n) (pos : 0 < n) (xs : Tape n) : Log :=
  (unitsLog a n ++ tableLog p q a out X 0 (rows xs)) ++
    (scanLog out (pos.trans_le (Nat.le_add_right n xs.length)) (scores X 0 (rows xs)) ++ [none,none,none])

/-- Execution of the entire physical program, prior to interpreting scores.
No rational data or full rank is needed to execute the code. -/
theorem physical_exact (pos : 0 < n) (h : Input p q a out X xs s)
    (buf : Buffers W p q a out m n xs.length)
    (hw : measured s p q a m n xs.length ≤ w)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W text s y (ticks m n xs.length) (writes a out n xs.length)
        (accessLog p q a out X pos xs) ∧
      Published p q a out w X 0 (rows xs) (chosen X pos xs) y := by
  obtain ⟨hx,hv,hz⟩ := h.fits hw
  obtain ⟨b, init, ready⟩ := prepare_exact h buf
  obtain ⟨c, table, written⟩ := table_exact buf.toTableLayout ready hx hv hz (Nat.le_of_succ_le wide)
  obtain ⟨y, scan, result⟩ := finish_exact (by omega) buf.toTableLayout written wide
  have before := (init.enlarge (Finset.subset_union_left (s₂ := tableWrites out (n+xs.length)))).seq
    (table.enlarge Finset.subset_union_right)
  exact ⟨y, (before.enlarge Finset.subset_union_left).seq (scan.enlarge Finset.subset_union_right),
    result⟩

/-- A source address for the chosen row, in original suffix order. -/
noncomputable def source (a : ℕ) (X : IntTable m n) (pos : 0 < n) (xs : Tape n) : ℕ :=
  a + (chosen X pos xs).val * n

/-- Postcondition at the actual machine exit. It directly names the original
ordered tape, even for different replies having identical physical rows. -/
structure Result (p q a out w : ℕ) (Q : Basis m n) (X : IntTable m n) (e : ℚ)
    (pos : 0 < n) (xs : Tape n) (y : LinftySVP.Algorithm.Memory) : Prop extends
    Published p q a out w X 0 (rows xs) (chosen X pos xs) y where
  trialCount : y 126 = (xs.length : ℤ)
  prepared : PreparedRows a xs y
  positive : 0 < y 220
  first : FirstPositive (scores X 0 (rows xs)) (n+xs.length) (chosen X pos xs)
  winner : rows xs (chosen X pos xs) = SVPBoost.select Q pos Greedy.tie xs
  selected : RowAt y (source a X pos xs) (SVPBoost.select Q pos Greedy.tie xs)
  scaled : ∀ i : Fin (n+xs.length), (y (out+i.val) : ℚ) =
    e^2 * SVPBoost.score Q (rows xs i)
  zero : ∀ i : Fin (n+xs.length), y (out+i.val) = 0 ↔ rows xs i = 0
  safe : SVPBoost.Safe Q pos (SVPBoost.select Q pos Greedy.tie xs)

theorem result_of_published (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (pub : Published p q a out w X 0 (rows xs) (chosen X pos xs) y)
    (count : y 126 = (xs.length : ℤ)) : Result p q a out w Q X e pos xs y := by
  have first := chosen_first clear full pos xs
  have win := chosen_eq clear full pos xs
  refine ⟨pub,count,?_,pub.value.symm ▸ first.positive,first,win,?_,?_,?_,
    SVPBoost.select_safe Q pos Greedy.tie full xs⟩
  · intro i
    have hz := pub.input.zs (Fin.natAdd n i)
    rw [rows_reply, Fin.val_natAdd, Nat.add_mul, ← Nat.add_assoc] at hz
    exact hz
  · rw [← win]
    exact pub.row
  · intro i
    rw [pub.cache i, SVPBoost.score_eq]
    exact clear.scaled _
  · intro i
    rw [pub.cache i]
    exact clear.zero full _

theorem exact_result (pos : 0 < n) (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (h : Input p q a out X xs s) (buf : Buffers W p q a out m n xs.length)
    (hw : measured s p q a m n xs.length ≤ w)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W text s y (ticks m n xs.length) (writes a out n xs.length)
      (accessLog p q a out X pos xs) ∧ Result p q a out w Q X e pos xs y := by
  obtain ⟨y, path, pub⟩ := physical_exact pos h buf hw wide
  have := buf.zHigh
  have := buf.outHigh
  have keep := path.frame 126 (by rw [mem_writes]; omega)
  exact ⟨y, path, result_of_published clear full pub (keep.trans h.count)⟩

theorem Result.read (r : Result p q a out w Q X e pos xs y) :
    Edge.rowView y (y 53).toNat n = SVPBoost.select Q pos Greedy.tie xs := by
  rw [r.ptr, Int.toNat_natCast]
  exact funext r.selected

theorem Result.best (r : Result p q a out w Q X e pos xs y) :
    ∀ i : Fin (n+xs.length), 0 < y (out+i.val) →
      y 220 ≤ y (out+i.val) ∧ (y 220 = y (out+i.val) → (y 33).toNat ≤ i.val) := by
  intro i
  rw [r.value,r.index,r.cache i,Int.toNat_natCast]
  exact fun hp => ⟨r.first.minimal i i.isLt hp,r.first.first i i.isLt⟩

/-- The actual return registers satisfy the address equation without ghost indices. -/
theorem Result.address (r : Result p q a out w Q X e pos xs y) :
    (y 33).toNat < n + xs.length ∧ (y 53).toNat = a + (y 33).toNat*n ∧
      (y 53).toNat + n ≤ a + (n+xs.length)*n ∧ y (out+(y 33).toNat) = y 220 := by
  rw [r.index,r.ptr,Int.toNat_natCast,Int.toNat_natCast,Nat.add_assoc]
  exact ⟨(chosen X pos xs).isLt,rfl,Nat.add_le_add_left (Edge.row_end _ _) _,
    (r.cache _).trans r.value.symm⟩

#print axioms physical_exact
#print axioms exact_result
#print axioms Result.read
#print axioms Result.best
#print axioms Result.address

end CVPRelease.ShortestRAM
