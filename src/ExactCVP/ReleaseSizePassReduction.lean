import ExactCVP.ReleaseSizePassOrder

/-! # The row-major ABI and identification with greedy size reduction -/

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

variable {m : ℕ} {A : Spec.Basis m n} {P : Code} {x : MachineState}

/-- This equality is valid on arbitrary integer tables. The untouched
suffix of the solve becomes the diagonal and strict lower triangle. -/
theorem triangular (C : Table n) (i j : Fin n) (h : j.val ≤ i.val) :
    Backsolve.change C i j = if i = j then 1 else 0 := by
  have zero : correction C j i = 0 :=
    Backsolve.fixed C (BackRAM.column C j) (fun _ => 0) (fun _ => 0) i h
  rw [Backsolve.change, zero, sub_zero]

theorem Written.words (h : Written a d w C y) :
    WordsAt y d (zm (Backsolve.change C)) :=
  Edge.tableAt_iff_words.mp h.values

theorem Written.flat (h : Written a d w C y) :
    Edge.RegionFits y d (n*n) (Backsolve.limit n w) := by
  intro r hr
  let k : Fin (n*n) := ⟨r, hr⟩
  have b := h.bound k.divNat k.modNat
  rw [Nat.add_assoc, Edge.flat_index] at b
  exact b

/-- Identify the actual signed table in memory. Geometry enters only here. -/
theorem Written.reduction (h : Written a d w C y) (cache : Backsolve.MatrixCache C A) :
    TableAt y d (CVPBase.lllReducePass A).2 := by
  rw [← Backsolve.change_eq cache]
  exact h.values

theorem Written.reduction_words (h : Written a d w C y) (cache : Backsolve.MatrixCache C A) :
    WordsAt y d (zm (CVPBase.lllReducePass A).2) := by
  rw [← Backsolve.change_eq cache]
  exact h.words

/-- All input hypotheses are on the three arguments and the resident
cache. The same execution also witnesses the exact ordered access log. -/
theorem pass_contract (hi : 258 ≤ a) (gap : a+n*n ≤ d)
    (h : Input a d C s) (fit : FitsTable w C) :
    Runs (window d n w) passText s (passTicks n) (writes d n) (Result a d w C s) ∧
    PrefixIn passText s (passTicks n) (writes d n) ∧
    Observed passText s (passLog a d C) ∧
    outputs d n (passLog a d C) = (List.ofFn (columnStores d C)).flatten := by
  have l := layout (w := w) hi gap
  obtain ⟨_, path, done⟩ := pass_exact l h fit (wide ..)
  exact ⟨path.runs ⟨done, kept l.dest path.frame⟩, path.writes, path.accesses, pass_order ..⟩

theorem pass_clean_tail (hi : 258 ≤ a) (gap : a+n*n ≤ d)
    (h : Input a d C s) (fit : FitsTable w C) (clean : Guest.Clean d s) :
    Runs (window d n w) passText s (passTicks n) (writes d n)
      (fun y => Result a d w C s y ∧ Guest.Clean (d+n*n+n) y) :=
  (pass_contract hi gap h fit).1.result fun _ _ result => ⟨result, result.clean clean⟩

/-- The placed program returns the integer right factor for both products,
together with its flat representation and bit bound. -/
theorem pass_lll (hi : 258 ≤ a) (gap : a+n*n ≤ d)
    (h : Input a d C x.mem) (fit : FitsTable w C) (cache : Backsolve.MatrixCache C A)
    (live : x.halted = false) (code : At P x.pc (passProgram x.pc)) :
    ∃ z, Paid P x z a d w C ∧ z.mem 239 = ((d+n*n+n : ℕ) : ℤ) ∧
      TableAt z.mem d (CVPBase.lllReducePass A).2 ∧
      WordsAt z.mem d (zm (CVPBase.lllReducePass A).2) ∧
      Edge.RegionFits z.mem d (n*n) (Backsolve.limit n w) := by
  obtain ⟨z, paid⟩ := pass_paid hi gap h fit live code
  exact ⟨z, paid, paid.result.front, paid.result.reduction cache, paid.result.reduction_words cache,
    paid.result.flat⟩

#print axioms triangular
#print axioms Written.words
#print axioms Written.flat
#print axioms Written.reduction
#print axioms pass_contract
#print axioms pass_clean_tail
#print axioms pass_lll

end CVPRelease.SizePass
