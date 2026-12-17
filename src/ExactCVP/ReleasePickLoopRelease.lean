import ExactCVP.ReleasePickLoopCost
import ExactCVP.ReleasePickLoopWords

/-! # Combined specification for a caller or continuation -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

variable {entry z : State} {P : Program} {L : ℕ}

/-- These are properties of one placed execution with the same fuel,
initial state, and return state. The endpoint L only has to accommodate
the fragment. It can be set to entry.pc + 110. -/
structure Placed (a : Fin m → Fraction) (d : Arrays) (p : Fraction)
    (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) (P : Program) (entry z : State) (L : ℕ) : Prop where
  execution : Execution (searchWindow a d p n) text writes P entry z
    (fuel xs s n) (ticks m n) L
  bounds : Budget a d p n P entry z (fuel xs s n) L
  prices : Metered P entry z (fuel xs s n) (addrBits d m L)
    (wordBound (fieldBits a p) (ScalarBounds.bits n) (addrBits d m L))
  visits : Timeline P entry a d p xs s n
  exhaustive : AllCalls P entry xs s n

theorem Placed.continue_run (h : Placed a d p xs s n P entry z L) (j : ℕ) :
    run P (fuel xs s n + j) entry = run P j z :=
  h.execution.continue_run j

theorem Placed.preserved (h : Placed a d p xs s n P entry z L)
    (hj : j ≤ fuel xs s n) {x : State} (hx : x ∈ (run P j entry).support) :
    WordsAt x.mem 200 [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m, ↑n] ∧
    WordsAt x.mem 208 [p.num, p.den] ∧ view x.mem d m = a ∧
    SameOutside writes entry.mem x.mem := by
  obtain ⟨src, frame, _⟩ := h.bounds.prefixBound j hj x hx
  obtain ⟨header, variance, data⟩ := src.words
  exact ⟨header, variance, data, frame⟩

/-- The complete placed search. The five output words, the first-minimum
property and the exact source values are in Answer. -/
theorem placed (hn : 0 < n) (sep : Apart d m writes)
    (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n entry.mem) (live : entry.halted = false) :
    ∃ z, Answer a d p xs s n z.mem ∧
      ∀ P, At P entry.pc (fragment ctl (lowered text) entry.pc) →
        ∀ L, entry.pc+110 ≤ L → Placed a d p xs s n P entry z L := by
  obtain ⟨z, ans, go⟩ := trace hn sep hx hs src live
  refine ⟨z, ans, fun P code L lim => ?_⟩
  obtain ⟨e, costs, timeline⟩ := go P code L lim
  exact ⟨e, costs, metered e code lim, timeline, all_calls e code hn sep hx hs src live⟩

/-- At the first and every following call the power fits the same
polynomial window. In particular the returned R has this exact size. -/
theorem Answer.power_bits (ans : Answer a d p xs s n u) :
    bits (u 54) = ell n * (24 * Pick.choose xs s n) + 1 ∧
    bits (u 54) ≤ uniformBits a p n := by
  rw [ans.saved.pow]
  exact ⟨PickScan.power_bits .., (pair_le.mp (uniform_fit ans.range.2)).2.2⟩

/-- Prefix and output bounds can be used immediately in the next call,
even if the first call used all registers in its write set. -/
theorem Answer.reenter (ans : Answer a d p xs s n u)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s) :
    Runs (searchWindow a d p n) text u (ticks m n) writes (Answer a d p xs s n) := by
  have hn : 0 < n := by
    by_contra! le
    have upper := ans.range.2
    have lower := ans.range.1
    have zero : Pick.count n = 0 := by rw [Nat.eq_zero_of_le_zero le]; decide
    rw [zero] at upper
    omega
  exact intrinsic hn sep hx hs ans.source

#print axioms placed
#print axioms Placed.preserved
#print axioms Placed.continue_run
#print axioms Answer.power_bits
#print axioms Answer.reenter

end CVPRelease.PickLoop
