import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseTiny
import ExactCVP.ReleaseScoreRAMWire
import ExactCVP.ReleaseScoreRAMAccess
import ExactCVP.ReleaseScoreRAMTest

/-!
# Deterministic scoring of resident signed coefficient vectors

The returning fragments are fixed LinftySVP texts. For the scalar entry,
210 and 211 contain m and n, and 212 through 214 contain the bases of
the row-major matrix X, the target v and the coefficient vector z.
Register 220 receives the sum of the squared integer residuals.

The table entry interprets 214 as the base of u consecutive rows of
stride n. Register 215 holds u and 216 the score destination. ID i is
stored at destination + i. On exit, 28 and 31 point just past the
coefficient and score tables. All input registers are preserved.
The optional selector additionally returns the first minimizing ID in
33 and its score in 220. Only the selector requires a nonempty table.

* `score_contract` and `table_contract` expose the exact prefix and frame
  together with the compositional runs. `table_store_at` gives the tick,
  address and value of each actual store in arbitrary surrounding code.
  `score_indirect_safe` and `table_indirect_safe` locate every indirect read
  in the original inputs and bound the transferred values.
* `score_placed`, `table_placed` and `select_placed` give charged spans.
  The corresponding `_from_memory` theorems use only physical inputs,
  with the explicit `wordBound` and `tickPrice` in `Returned`.
* `original_run`, `original_table_run` and `original_select_run` identify the
  key and original ordering. `wire_run`, `list_run` and `list_select_run`
  derive widths using the original input length. Clearing itself is external.
* `no_rows`, `no_columns`, `zero_stride`, `empty_table`, `Test.signed_scalar`,
  `Test.signed_table` and `Test.signed_select` exercise boundary cases.
-/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm (Memory)
open LinftySVP.Layered.Main (Window Window.env)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Edge (Fits FitsTable Observed)
open Split (IntTable)

variable {W : Window} {s : Memory} {p q r out m n u w : ℕ}
  {X : IntTable m n} {v : Fin m → ℤ} {z : Fin n → ℤ} {Z : IntTable u n}

theorem score_contract (lay : Layout W p q r m n) (h : ScoreInput p q r X v z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    Runs W scoreText s (scoreTicks m n) scoreWrites (fun y =>
      Scored p q r w X v z y ∧ SameOutside scoreWrites s y ∧
      y 220 = ∑ i, ((∑ j, X i j * z j) - v i)^2) ∧
    PrefixIn scoreText s (scoreTicks m n) scoreWrites ∧
    Observed scoreText s (scoreLog p q r X v z) ∧
    scoreTicks m n ≤ 17*((m+1)*(n+1)) := by
  obtain ⟨_, path, result⟩ := score_exact lay h hx hv hz wide
  exact ⟨path.runs ⟨result, path.frame, result.value⟩, path.writes, path.accesses, (score_rate m n).2⟩

theorem table_contract (lay : TableLayout W p q r out m n u) (h : TableInput p q r out X v Z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    Runs W tableText s (tableTicks u m n) (tableWrites out u) (fun y =>
      Written p q r out w X v Z y ∧ SameOutside (tableWrites out u) s y ∧
      y 28 = ((r+u*n : ℕ) : ℤ) ∧ y 31 = ((out+u : ℕ) : ℤ) ∧
      ∀ i : Fin u, y (out+i.val) = score X v (Z i)) ∧
    PrefixIn tableText s (tableTicks u m n) (tableWrites out u) ∧
    Observed tableText s (tableLog p q r out X v Z) ∧
    stores (tableLog p q r out X v Z) = List.ofFn (fun i : Fin u => (out+i.val, score X v (Z i))) ∧
    tableTicks u m n ≤ 17*((u+1)*(m+1)*(n+1)) := by
  obtain ⟨_, path, result⟩ := table_exact lay h hx hv hz wide
  exact ⟨path.runs ⟨result, path.frame, result.endpoints.ptr, result.endpoints.dest, result.values⟩,
    path.writes, path.accesses, table_order .., (table_rate u m n).2⟩

#print axioms scoreText
#print axioms tableText
#print axioms selectText
#print axioms scoreProgram
#print axioms tableProgram
#print axioms selectProgram
#print axioms score_contract
#print axioms table_contract
#print axioms table_store_at
#print axioms score_indirect_safe
#print axioms table_indirect_safe
#print axioms select_run
#print axioms score_from_memory
#print axioms table_from_memory
#print axioms select_from_memory
#print axioms original_run
#print axioms original_table_run
#print axioms original_select_run
#print axioms wire_run
#print axioms list_run
#print axioms list_select_run
#print axioms no_rows
#print axioms no_columns
#print axioms empty_table
#print axioms zero_stride
#print axioms Test.signed_scalar
#print axioms Test.signed_table
#print axioms Test.signed_select

end CVPRelease.ScoreRAM
