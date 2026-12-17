import ExactCVP.ReleaseBackRAM
import ExactCVP.ReleaseBacksolveReduction
import ExactCVP.ReleaseSizePassReduction
import ExactCVP.ReleaseSizePassTest

/-!
# A physical greedy size-reduction pass

The fixed 91-instruction fragment `passText` takes n, a and d in registers
230–232. It reads a signed square cache at a, writes the full change matrix
at d and reuses the n words at d+n² for all corrections. Register 239 holds
d+n²+n on return. No register or payload has to be cleared by the caller.

* `size_pass` gives the compositional contract including the exact prefix.
* `pass_exact` and `pass_run` also work in larger caller-selected windows.
* `pass_paid` gives the deterministic return, prefix bounds, frame at every
  tick and polynomial charge, with no restriction on the entry PC.
* `pass_order` and `stores_at` specify the ordered physical output stores.
* `pass_lll_run` and `pass_lll` identify the right factor under MatrixCache.
* `pass_clean_tail` and `pass_paid_clean` transport a zero tail if available.
-/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

variable {W : Window} {s y : Mem} {n w a d k : ℕ} {C : Table n}

/-- Space consists of 26 fixed registers, the output and a single work row. -/
theorem space (hd : 258 ≤ d) : (writes d n).card = n*n+n+26 := by
  have dis : Disjoint low (rg d (n*n+n)) := by
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    rw [mem_low] at hr
    rw [mem_rg] at hr'
    omega
  rw [writes, Finset.card_union_of_disjoint dis, show low.card = 26 by decide]
  simp [rg, Nat.add_comm]

/-- End-to-end interface. The old contents of the destination and work row
are unrestricted, including their bit sizes. -/
theorem size_pass (hi : 258 ≤ a) (gap : a+n*n ≤ d)
    (dim : s 230 = (n : ℤ)) (base : s 231 = (a : ℤ)) (dest : s 232 = (d : ℤ))
    (cache : TableAt s a C) (fit : FitsTable w C) :
    Runs (window d n w) passText s (tickPoly n) (writes d n) (fun y =>
      TableAt y d (Backsolve.change C) ∧ WordsAt y d (zm (Backsolve.change C)) ∧
      Edge.RegionFits y d (n*n) (Backsolve.limit n w) ∧
      y 214 = ((d+n*n : ℕ) : ℤ) ∧ y 239 = ((d+n*n+n : ℕ) : ℤ) ∧
      Input a d C y ∧ SameOutside (writes d n) s y ∧ Kept d n s y) ∧
    PrefixIn passText s (tickPoly n) (writes d n) ∧
    (∀ (P : Code) (x : MachineState), x.mem = s → x.halted = false →
      At P x.pc (passProgram x.pc) →
      ∃ z, Paid P x z a d w C ∧ ∀ i j : Fin n,
        ∃ t < tickPoly n, ∀ u ∈ (execute P t x).support,
          Chunks.indirect u.mem P[u.pc]? =
            some (.write (d+i.val*n+j.val) (Backsolve.change C i j))) := by
  have input : Input a d C s := ⟨dim, base, dest, cache⟩
  have eq : passTicks n = tickPoly n := ticks_eq n
  rw [← eq]
  obtain ⟨path, pre, _⟩ := pass_contract hi gap input fit
  refine ⟨path.result ?_, pre, ?_⟩
  · intro y fr h
    exact ⟨h.values, h.words, h.flat, h.scratch, h.front, h.input, fr, h.toKept⟩
  · intro P x mem live code
    obtain ⟨z, paid⟩ := pass_paid hi gap (mem.symm ▸ input) fit live code
    exact ⟨z, paid, stores_at paid.trace⟩

/-- A direct call rule for composing either downstream multiplication. -/
theorem pass_lll_run {m : ℕ} {A : Spec.Basis m n}
    (l : Layout W a d n) (h : Input a d C s) (fit : FitsTable w C)
    (width : BackRAM.width n w n ≤ (W.env 0).width) (cache : Backsolve.MatrixCache C A) :
    Runs W passText s (passTicks n) (writes d n) (fun y =>
      Result a d w C s y ∧ TableAt y d (CVPBase.lllReducePass A).2 ∧
      WordsAt y d (zm (CVPBase.lllReducePass A).2)) :=
  (pass_run l h fit width).result fun _ fr done =>
    ⟨⟨done, kept l.dest fr⟩, done.reduction cache, done.reduction_words cache⟩

#print axioms initOps
#print axioms selectOps
#print axioms startOps
#print axioms deltaOps
#print axioms valueOps
#print axioms storeOps
#print axioms advanceOps
#print axioms scatterBody
#print axioms scatterText
#print axioms columnBody
#print axioms passText
#print axioms passProgram
#print axioms pass_clean
#print axioms pass_size
#print axioms space
#print axioms ticks_eq
#print axioms tickPoly_mono
#print axioms wordPoly_mono
#print axioms unitPoly_mono
#print axioms pricePoly_mono
#print axioms price_le
#print axioms ticks_le_price
#print axioms call_exact
#print axioms scatter_exact
#print axioms column_exact
#print axioms pass_exact
#print axioms pass_run
#print axioms pass_contract
#print axioms pass_placed
#print axioms pass_paid
#print axioms pass_from_memory
#print axioms pass_order
#print axioms stores_at
#print axioms pass_clean_tail
#print axioms pass_paid_clean
#print axioms size_pass
#print axioms pass_lll_run
#print axioms pass_lll
#print axioms Test.empty_run
#print axioms Test.singleton
#print axioms Test.signed_run
#print axioms Test.signed_order
#print axioms Test.placed

end CVPRelease.SizePass
