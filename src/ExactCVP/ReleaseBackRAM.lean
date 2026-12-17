import ExactCVP.ReleaseBackGrowth
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseBackRAMAccess
import ExactCVP.ReleaseBackRAMClients
import ExactCVP.ReleaseBackRAMBoundary
import ExactCVP.ReleaseBackRAMTest

/-!
# One charged signed backsolve on the resident integer cache

`backText` is a single deterministic 57-instruction returning fragment.
On entry the words at 210 through 217 hold n, k, the row-major matrix base,
target base, output base, target stride, optional offset base and a 0/1 flag.
All eight are preserved. The offset base is ignored in mode 0. The working
cells are 20–29, 202 and compiler control 256. The caller can supply arbitrary
old values there and throughout the n-word output.

* `back_contract` gives the compositional run, exact prefix, memory frame,
  output equation and ordered indirect trace. `back_exact` exposes its witness.
* `back_placed` gives the span at arbitrary PC. `back_paid` uses an explicit
  polynomial word bound and charges every tick. `back_from_memory` derives
  the mathematical arguments directly from the resident arrays.
* `stores_at` locates both passes' stores in the caller. `back_indirect_safe`
  bounds every indirect transfer, including reads from the changing output.
* `column_run` takes a target column from the cache for size reduction.
  `vector_run` uses a contiguous target and resident enumeration offsets.
  Both execute the same text. `zero_cut` and `empty` need no payload bounds.
-/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm renaming Memory → Mem
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Window Window.env)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Backsolve (Table Vec Small)
open Edge (Observed)

variable {W : Window} {s y : Mem} {p : Ports} {n k w : ℕ} {A : Table n} {b o : Vec n}

/-- This includes word 216 even in zero-offset mode. -/
theorem header_preserved (l : Layout W p n) (fr : SameOutside (writes p.out n) s y) :
    ∀ a, 210 ≤ a → a ≤ 217 → y a = s a := by
  have := l.outHigh
  intro a lo hi
  apply fr
  rw [mem_writes]
  omega

/-- The logical result and the physical access order refer to the very
same execution. In particular, the first n stores are all zeros. -/
theorem back_contract (l : Layout W p n) (hk : k ≤ n) (h : Input p k A b o s)
    (small : Small w A b o) (wide : width n w p.stride ≤ (W.env 0).width) :
    Runs W backText s (backTicks n k) (writes p.out n) (fun y =>
      Solved p k w A b o y ∧ SameOutside (writes p.out n) s y ∧
      (∀ a, 210 ≤ a → a ≤ 217 → y a = s a) ∧
      ∀ i : Fin n, y (p.out+i.val) = Backsolve.solve A b o k i) ∧
    PrefixIn backText s (backTicks n k) (writes p.out n) ∧
    Observed backText s (backLog p A b o hk) ∧
    ScoreRAM.stores (backLog p A b o hk) =
      List.ofFn (fun j : Fin n => (p.out+j.rev.val, (0 : ℤ))) ++
      List.ofFn (fun j : Fin k =>
        (p.out+j.rev.val, Backsolve.solve A b o k (j.rev.castLE hk))) ∧
    backTicks n k = 6*n + k*(10*n+30) + 12 ∧ (writes p.out n).card = n+12 := by
  obtain ⟨_, path, result⟩ := back_exact l hk h small wide
  exact ⟨path.runs ⟨result, path.frame, header_preserved l path.frame, result.values⟩,
    path.writes, path.accesses, back_order .., ticks_eq .., space l.outHigh⟩

#print axioms clearText
#print axioms ScoreRAM.dotText
#print axioms chooseText
#print axioms valueText
#print axioms rowBody
#print axioms reverseText
#print axioms backText
#print axioms backProgram
#print axioms back_clean
#print axioms back_size
#print axioms ticks_le
#print axioms window_width
#print axioms window_price
#print axioms backLog_length
#print axioms back_contract
#print axioms back_exact
#print axioms back_run
#print axioms back_placed
#print axioms back_paid
#print axioms back_from_memory
#print axioms stores_at
#print axioms back_indirect_safe
#print axioms column_run
#print axioms vector_run
#print axioms zero_cut
#print axioms empty
#print axioms Test.empty_run
#print axioms Test.just_clear
#print axioms Test.signed_column
#print axioms Test.signed_vector
#print axioms Test.placed_vector
#print axioms Test.nonpositive_diagonal

end CVPRelease.BackRAM
