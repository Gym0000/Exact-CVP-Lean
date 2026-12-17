import ExactCVP.ReleaseShortestRAMInput

/-! Handoff rules for a dynamically repeated decoder. These lemmas describe
the rows it must leave behind. They add no machine instructions to the consumer. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open SVPBoost (Tape Reply)

variable {s y : LinftySVP.Algorithm.Memory} {n a cap : ℕ} {xs : Tape n}

theorem prepared_nil (a n : ℕ) (s : LinftySVP.Algorithm.Memory) :
    PreparedRows a ([] : Tape n) s := fun i => Fin.elim0 i

/-- The caller may use any write footprint that spares the completed rows. -/
theorem PreparedRows.frame (h : PreparedRows a xs s) {F : Finset ℕ}
    (fr : SameOutside F s y) (dis : Disjoint (rg (a+n*n) (xs.length*n)) F) :
    PreparedRows a xs y := by
  intro i j
  exact (fr _ (Finset.disjoint_left.mp dis (Edge.row_mem (a+n*n) i j))).trans (h i j)

/-- A physical return supplies either all n words in order, or rejection.
The caller must zero the rejected row even when the parser wrote a partial prefix. -/
theorem prepared_decode {out d : ℕ} {g v : LinftySVP.Algorithm.Memory} {tail : List Bool}
    {fs : List CVPBase.Encoding.Signed} {F : Finset ℕ}
    (old : PreparedRows a xs s) (fr : SameOutside F s y)
    (dis : Disjoint (rg (a+n*n) (xs.length*n)) F)
    (returned : Decode.Result n cap out d g fs tail v)
    (accept : v 2 = 1 → ∀ j : Fin n, y (a+n*n+xs.length*n+j.val) = v (d+j.val))
    (reject : v 2 ≠ 1 → ∀ j : Fin n, y (a+n*n+xs.length*n+j.val) = 0) :
    PreparedRows a (xs ++ [Decode.reply n cap g]) y := by
  rw [prepared_snoc, ← returned.observed, Decode.observe]
  refine ⟨old.frame fr dis,?_⟩
  split
  · next h => exact accept h
  · next h => exact reject h

theorem PreparedRows.words (h : PreparedRows a xs s) :
    WordsAt s (a+n*n) (zm (Matrix.of (fun i : Fin xs.length => (xs.get i).getD 0))) :=
  Edge.tableAt_iff_words.mp h

/-- Bound all resident coefficients in terms of the decoder's observation
cap, independently of solver success, for an arbitrary list of raw memories. -/
theorem prepared_cap {gs : List LinftySVP.Algorithm.Memory} (pos : 0 < n)
    (h : PreparedRows a (gs.map (Decode.reply n cap)) s) :
    widthAt s (a+n*n) (gs.length*n) ≤ cap := by
  let xs := gs.map (Decode.reply n cap)
  have ht : TableAt s (a+n*n) (fun i : Fin xs.length => (xs.get i).getD 0) := h
  have bound (i : Fin xs.length) (j : Fin n) :
      LinftySVP.Algorithm.bits ((xs.get i).getD 0 j) ≤ cap := by
    have mem := List.get_mem xs i
    obtain ⟨g,_,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    cases e : Decode.reply n cap g with
    | none => exact Nat.zero_le _
    | some z =>
      have all := Decode.reply_widths pos e
      have single := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => 2*LinftySVP.Algorithm.bits (z j)+2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change LinftySVP.Algorithm.bits (z j) ≤ cap
      omega
  rw [widthAt_le]
  intro t ht'
  let i : Fin (xs.length*n) := ⟨t, by simpa [xs]⟩
  rw [show s (a+n*n+t) = _ from Edge.tableAt_iff_flat.mp ht i]
  exact bound _ _

#print axioms prepared_decode
#print axioms PreparedRows.words
#print axioms prepared_cap

end CVPRelease.ShortestRAM
