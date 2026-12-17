import ExactCVP.ReleaseWindowStepHandoff

/-! # Widths and exact loads of the selected pair -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

variable {xs : Fin (n-h) → ℚ} {b : Fraction}

theorem positive_bits (l : Room W a h C p H) :
    bits (positivePair p).num ≤ 2*H ∧ bits (positivePair p).den ≤ 2*H := by
  obtain ⟨pn,pd,_⟩ := l.raw
  have := bits_mul_le p.num p.den
  have := bits_mul_le p.den p.den
  simp only [positivePair]
  omega

theorem sixteen_bits : bits (16 : ℤ) = 5 := rfl

theorem rankProducts (hn : bits (n : ℤ) ≤ H) :
    bits (16 * (n : ℤ)) ≤ H+5 ∧ bits (16 * (n : ℤ) * n) ≤ 2*H+5 := by
  have := sixteen_bits
  have := bits_mul_le 16 (n : ℤ)
  have := bits_mul_le (16 * (n : ℤ)) (n : ℤ)
  omega

theorem divisor_bits (hd : bits b.den ≤ H) (sc : bits D ≤ H) (hn : bits (n : ℤ) ≤ H) :
    bits (b.den*D) ≤ 2*H ∧ bits (b.den*D*D) ≤ 3*H ∧ bits (divisor b D n) ≤ 5*H+5 := by
  have := (rankProducts hn).2
  have := bits_mul_le b.den D
  have := bits_mul_le (b.den*D) D
  have := bits_mul_le (b.den*D*D) (16 * (n : ℤ) * n)
  unfold divisor
  omega

theorem fetch_exact (l : Room W a h C p H) (high : 257 ≤ a)
    (out : Chosen a h C p xs s u) (j : Fin (n-h)) (loc : Located a n h j.val u) :
    Exact W (block fetchOps) u 9 handoffWrites
      (Fetched p (pivots C h j) C.denominator n) := by
  let d := descriptor a n h
  have big : 256 < d.nb ∧ 256 < d.db := by
    unfold d descriptor
    simp only [predecessors, diagonals, CacheRAM.targets]
    omega
  have ne : d.num j.val ≠ 63 := by unfold Arrays.num; omega
  have ne' : d.den j.val ≠ 63 := by unfold Arrays.den; omega
  have neq : d.den j.val ≠ 61 := by unfold Arrays.den; omega
  have pn : u 59 = (d.num j.val : ℤ) := loc.diag
  have pd : u 60 = (d.den j.val : ℤ) := loc.prev
  have num : u (d.num j.val) = (pivots C h j).num := out.answer.source.num j
  have den : u (d.den j.val) = (pivots C h j).den := out.answer.source.den j
  have vd : u 209 = (positivePair p).den := out.answer.source.vd
  apply Exact.of_block fetchOps
  · have top := l.layout.room
    have wd := l.word
    have nt : d.num j.val < W.hi := l.layout.num j
    have dt : d.den j.val < W.hi := l.layout.den j
    have nw := CenterRAM.addrWord nt.le
    have dw := CenterRAM.addrWord dt.le
    obtain ⟨nb, db⟩ := l.pivotBits j
    have sc := l.raw.2.2
    have sd := (positive_bits l).2
    have rank := (PickScan.pair_le.mp (l.pair (Nat.zero_le _))).1.2
    obtain ⟨rn, rn2⟩ := rankProducts rank
    obtain ⟨b1, b2, _⟩ := divisor_bits db sc rank
    have w16 := sixteen_bits
    simp at rank
    simp [fetchOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, pn, pd, ne, ne', neq, num, den, vd,
      out.input.rank, out.scale]
    omega
  · simp [fetchOps, writesIn, Named.Op.lower, writeAddress, handoffWrites]
  · constructor <;> simp [fetchOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      pn, pd, ne, ne', neq, num, den, vd, out.input.rank, out.scale, loc.flag, divisor]

/-- Bounds on both common numerators, the common denominator and the
signed difference. The rank and dyadic bounds use the original rank n. -/
structure ProductBounds (p b : Fraction) (D : ℤ) (n i H : ℕ) : Prop where
  right : bits (b.num * (positivePair p).den) ≤ 3*H
  div : bits (divisor b D n) ≤ 5*H+5
  first : bits ((positivePair p).num * power n i) ≤ 3*H
  upper : bits (PickScan.upper (positivePair p) n i).num ≤ 7*H
  left : bits ((PickScan.upper (positivePair p) n i).num * divisor b D n) ≤ 12*H+5
  den : bits ((positivePair p).den * divisor b D n) ≤ 7*H+5
  diff : bits (b.num * (positivePair p).den -
    (PickScan.upper (positivePair p) n i).num * divisor b D n) ≤ 12*H+6

theorem products (l : Room W a h C p H) (j : Fin (n-h)) (hi : i ≤ Pick.count n) :
    ProductBounds p (pivots C h j) C.denominator n i H := by
  obtain ⟨⟨_, rank⟩, dy, pow⟩ := PickScan.pair_le.mp (l.pair hi)
  obtain ⟨pn,pd⟩ := positive_bits l
  obtain ⟨bn,bd⟩ := l.pivotBits j
  have div := (divisor_bits bd l.raw.2.2 rank).2.2
  have h4 := (PickScan.powers_fit dy).2.1
  have r := bits_mul_le (pivots C h j).num (positivePair p).den
  have f := bits_mul_le (positivePair p).num (power n i)
  have w := bits_mul_le ((positivePair p).num * power n i) (fourth n)
  have d := bits_mul_le (positivePair p).den (divisor (pivots C h j) C.denominator n)
  have b := bits_mul_le (PickScan.upper (positivePair p) n i).num
    (divisor (pivots C h j) C.denominator n)
  simp only [PickScan.upper] at b
  constructor
  all_goals try simp only [PickScan.upper]
  all_goals try omega
  exact LinftySVP.Algorithm.bits_sub_bound _ _ (show _ ≤ 12*H+5 by omega) (by omega)

#print axioms fetch_exact
#print axioms products

end CVPRelease.WindowStep
