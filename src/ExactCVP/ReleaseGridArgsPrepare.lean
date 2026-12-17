import ExactCVP.ReleaseGridArgsPower

/-!
# Three divisions, the two table parameters and the forest budget

The lower and upper depths and both table sizes are computed for every
input. No branch bit selects one of them.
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

variable {W : Window} {s : Memory} {n H : ℕ} {c : Schedule}

def depthWrites : Finset ℕ := {120,121,122,124,128}
def tableWrites : Finset ℕ := {123,126,128}
def seedWrites : Finset ℕ := {128,129}
def prepWrites : Finset ℕ := {120,121,122,123,124,126,128,129}

structure Depths (c : Schedule) (n : ℕ) (v : Memory) : Prop where
  upper : v 120 = (hot c n : ℤ)
  lower : v 121 = (cold c n : ℤ)
  tags : v 122 = (labels c n : ℤ)
  reduced : v 124 = ((n - labels c n : ℕ) : ℤ)

structure Prepared (c : Schedule) (n : ℕ) (v : Memory) : Prop extends Depths c n v where
  tableSize : v 123 = (table n : ℤ)
  forest : v 126 = (ForestInput.count n 4 : ℤ)
  one : v 128 = 1
  exponent : v 129 = (labels c n : ℤ)

theorem depth_exact (c : Schedule) (room : 256 < W.hi)
    (fit : n+c.q.size+17 ≤ (W.env 0).width)
    (rank : s 240 = (n : ℤ)) (divisor : s 251 = (c.q : ℤ)) :
    ∃ v, ExactRun W (block depthOps) s v 5 depthWrites ∧ Depths c n v := by
  have nest := nested c n
  have le : labels c n ≤ n := by omega
  have hn := Setup.size_self n
  have hh := GridRAM.nat_fit (by omega : hot c n ≤ (W.env 0).width)
  have hl := GridRAM.nat_fit (by omega : labels c n ≤ (W.env 0).width)
  simp only [labels, hot, Int.natCast_ediv, Nat.cast_ofNat] at hh hl
  unfold labels hot at le
  refine ⟨_, ExactRun.ofBlock depthOps ?_ ?_, ?_⟩
  · simp [depthOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rank, divisor, addressBits, FasterSVP.RAM.bitsN, hh, hl,
      show bits (100000 : ℤ) = 17 by decide +kernel]
    omega
  · simp [depthOps, writesIn, Named.Op.lower, writeAddress, depthWrites]
  · constructor <;> simp [depthOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      rank, divisor, Nat.cast_sub le, cold, labels, hot, Int.natCast_ediv]

theorem table_exact (room : 256 < W.hi) (fit : 59*n+99 ≤ (W.env 0).width)
    (rank : s 240 = (n : ℤ)) :
    ∃ v, ExactRun W (block tableOps) s v 10 tableWrites ∧
      v 123 = (table n : ℤ) ∧ v 126 = (ForestInput.count n 4 : ℤ) := by
  have hn := Setup.size_self n
  have a := GridRAM.nat_fit (by omega : 59*n ≤ (W.env 0).width)
  have b := GridRAM.nat_fit fit
  have d := GridRAM.nat_fit (by omega : n+6 ≤ (W.env 0).width)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at a b d
  refine ⟨_, ExactRun.ofBlock tableOps ?_ ?_, ?_⟩
  · simp [tableOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rank, addressBits, FasterSVP.RAM.bitsN, a, b, d,
      show bits (59:ℤ) = 6 by decide +kernel, show bits (99:ℤ) = 7 by decide +kernel,
      show bits (100:ℤ) = 7 by decide +kernel, show bits (6:ℤ) = 3 by decide +kernel,
      show bits (32:ℤ) = 6 by decide +kernel]
    omega
  · simp [tableOps, writesIn, Named.Op.lower, writeAddress, tableWrites]
  · simp [tableOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rank,
      table, Int.natCast_ediv, forest_count]

theorem seed_exact (room : 256 < W.hi) (fit : n+1 ≤ (W.env 0).width)
    (tags : s 122 = (labels c n : ℤ)) :
    ∃ v, ExactRun W (block seedOps) s v 2 seedWrites ∧
      v 128 = 1 ∧ v 129 = (labels c n : ℤ) := by
  have := nested c n
  have hl := Setup.size_self (labels c n)
  refine ⟨_, ExactRun.ofBlock seedOps ?_ ?_, ?_⟩
  · simp [seedOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, tags, addressBits, FasterSVP.RAM.bitsN, show bits (1:ℤ) = 1 from rfl]
    omega
  · simp [seedOps, writesIn, Named.Op.lower, writeAddress, seedWrites]
  · simp [seedOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, tags]

theorem prepare_exact (c : Schedule) (room : 256 < W.hi)
    (fit : width n H c.q.size ≤ (W.env 0).width)
    (rank : s 240 = (n : ℤ)) (divisor : s 251 = (c.q : ℤ)) :
    ∃ v, ExactRun W prepare s v 17 prepWrites ∧ Prepared c n v := by
  unfold width at fit
  obtain ⟨u, a, d⟩ := depth_exact c room (by omega) rank divisor
  obtain ⟨v, b, ht, hf⟩ := table_exact room (n := n) (by omega)
    ((a.frame 240 (by decide)).trans rank)
  obtain ⟨w, g, one, exp⟩ := seed_exact room (n := n) (c := c) (by omega)
    ((b.frame 122 (by decide)).trans d.tags)
  have fr := frame_union_trans b.frame g.frame
  refine ⟨w, (a.enlarge (F := prepWrites) (by decide)).seq
    ((b.enlarge (by decide)).seq (g.enlarge (by decide))), ?_⟩
  exact ⟨⟨(fr 120 (by decide)).trans d.upper, (fr 121 (by decide)).trans d.lower,
    (fr 122 (by decide)).trans d.tags, (fr 124 (by decide)).trans d.reduced⟩,
    (g.frame 123 (by decide)).trans ht, (g.frame 126 (by decide)).trans hf, one, exp⟩

#print axioms prepare
#print axioms prepare_exact

end CVPRelease.GridArgs
