import ExactCVP.ReleaseGridArgsPrepare

/-!
# Complete execution of the fixed counter program

The first power supplies the trial multiplicity. The second is the divisor
that selects the scheduled prefix of the same movement array.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)

variable {W : Window} {s v : Memory} {n H o : ℕ} {c : Schedule}

def bridgeWrites : Finset ℕ := {125,128,129}
def tailWrites : Finset ℕ := {125,127,128,129,130,256}

theorem bridge_exact (room : 256 < W.hi) (fit : n+8 ≤ (W.env 0).width)
    (upper : s 120 = (hot c n : ℤ)) (lower : s 121 = (cold c n : ℤ))
    (scale : s 130 = ((2^labels c n : ℕ) : ℤ)) :
    ∃ v, ExactRun W (block bridgeOps) s v 6 bridgeWrites ∧
      v 125 = ((GridSolve.blockSize c n * 4 : ℕ) : ℤ) ∧ v 128 = 1 ∧
      v 129 = (shift c n : ℤ) := by
  have nest := nested c n
  have le : cold c n ≤ hot c n := by omega
  have hi := Setup.size_self (hot c n)
  have lo := Setup.size_self (cold c n)
  have sc : bits ((2^labels c n : ℕ) : ℤ) ≤ (W.env 0).width := by
    rw [Setup.bits_nat, Nat.size_pow]
    omega
  have gap := GridRAM.nat_fit (by omega : hot c n - cold c n ≤ (W.env 0).width)
  rw [Nat.cast_sub le] at gap
  rw [Nat.cast_pow, Nat.cast_ofNat] at sc
  refine ⟨_, ExactRun.ofBlock bridgeOps ?_ ?_, ?_⟩
  · simp [bridgeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, upper, lower, scale, sc, gap, addressBits,
      FasterSVP.RAM.bitsN, show bits (128:ℤ) = 8 by decide +kernel,
      show bits (132:ℤ) = 8 by decide +kernel, show bits (1:ℤ) = 1 from rfl]
    omega
  · simp [bridgeOps, writesIn, Named.Op.lower, writeAddress, bridgeWrites]
  · simp [bridgeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, upper, lower,
      scale, pair_count, shift, Nat.cast_sub le]

theorem divide_exact (room : 256 < W.hi) (fit : 4*H+132*n+51 ≤ (W.env 0).width)
    (total : s 105 = (Moves.repetitions H (hot c n) 4 : ℤ))
    (scale : s 130 = ((2^shift c n : ℕ) : ℤ)) :
    ∃ v, ExactRun W (block divideOps) s v 1 {127} ∧
      v 127 = (Moves.repetitions H (cold c n) 4 : ℤ) := by
  have := shift_le c n
  have := nested c n
  have kw := MoveCount.count_size H (hot c n)
  have sc : bits ((2^shift c n : ℕ) : ℤ) ≤ (W.env 0).width := by
    rw [Setup.bits_nat, Nat.size_pow]
    omega
  rw [Nat.cast_pow, Nat.cast_ofNat] at sc
  refine ⟨_, ExactRun.ofBlock divideOps ?_ ?_, ?_⟩
  · simp [divideOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, total, scale, sc, addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [divideOps, writesIn, Named.Op.lower, writeAddress]
  · rw [← quotient c n H]
    simp [divideOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      total, scale, Int.natCast_ediv]

/-- All six non-exponential values survive both loops. -/
theorem powers_exact (room : 256 < W.hi) (fit : width n H c.q.size ≤ (W.env 0).width)
    (total : s 105 = (Moves.repetitions H (hot c n) 4 : ℤ)) (h : Prepared c n s) :
    ∃ v, ExactRun W powers s v (15 + 5 * (labels c n + shift c n)) tailWrites ∧
      Counters c n H v := by
  have := nested c n
  have := shift_le c n
  unfold width at fit
  obtain ⟨u, first, _, scale, _⟩ := power_exact room (e := labels c n) (by omega) h.one h.exponent
  obtain ⟨a, mid, trials, one, exp⟩ := bridge_exact (c := c) (n := n) room (by omega)
    ((first.frame 120 (by decide)).trans h.upper) ((first.frame 121 (by decide)).trans h.lower) scale
  obtain ⟨b, second, _, divisor, _⟩ := power_exact room (e := shift c n) (by omega) one exp
  have fr := frame_union_trans first.frame (frame_union_trans mid.frame second.frame)
  obtain ⟨v, last, shorter⟩ := divide_exact (c := c) (n := n) (H := H) room (by omega)
    ((fr 105 (by decide)).trans total) divisor
  have path := (first.enlarge (F := tailWrites) (by decide)).seq
    ((mid.enlarge (by decide)).seq ((second.enlarge (by decide)).seq (last.enlarge (by decide))))
  rw [show 15+5*(labels c n+shift c n) =
    5*labels c n+4+(6+(5*shift c n+4+1)) by omega]
  have tail := frame_union_trans second.frame last.frame
  have f := path.frame
  exact ⟨v, path, (f 120 (by decide)).trans h.upper, (f 121 (by decide)).trans h.lower,
    (f 122 (by decide)).trans h.tags, (f 123 (by decide)).trans h.tableSize,
    (f 124 (by decide)).trans h.reduced, (tail 125 (by decide)).trans trials,
    (f 126 (by decide)).trans h.forest, shorter⟩

/-- One memory and one tick count work for every relocation. The five
caller words are unchanged. All other initial cells are arbitrary. -/
theorem exact_in (room : 256 < W.hi) (fit : width n H c.q.size ≤ (W.env 0).width)
    (h : Input c n H o s) :
    ∃ v, ExactRun W text s v (ticks c n) writes ∧ Result c n H o v := by
  obtain ⟨u, start, ready⟩ := prepare_exact c room fit h.rank h.divisor
  obtain ⟨v, rest, out⟩ := powers_exact room fit ((start.frame 105 (by decide)).trans h.total) ready
  have path := (start.enlarge (F := writes) (by decide)).seq (rest.enlarge (by decide))
  rw [ticks, show 32+5*(labels c n+shift c n) = 17+(15+5*(labels c n+shift c n)) by omega]
  exact ⟨v, path, h.keep path.frame, out⟩

theorem execution (h : Input c n H o s) :
    ∃ v, ExactRun (account c n H) text s v (ticks c n) writes ∧ Result c n H o v :=
  exact_in (W := account c n H) (by decide : 256 < 258) (window_fits _) h

theorem runs (h : Input c n H o s) :
    Runs (account c n H) text s (ticks c n) writes (Result c n H o) := by
  obtain ⟨_, path, out⟩ := execution h
  exact path.runs out

theorem polynomial_runs (h : Input c n H o s) :
    Runs (account c n H) text s (32+665*n) writes (Result c n H o) :=
  (runs h).mono (Finset.Subset.refl _) (ticks_le c n) (fun _ _ out => out)

#print axioms powers
#print axioms ticks
#print axioms divide_exact
#print axioms execution
#print axioms runs
#print axioms polynomial_runs

end CVPRelease.GridArgs
