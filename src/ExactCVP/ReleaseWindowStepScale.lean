import ExactCVP.ReleasePickLoop
import ExactCVP.ReleaseAdjCheck
import ExactCVP.ReleaseGramRebase

/-! # The common scale in a window search on a suffix -/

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

/-- Both signs are allowed. The positivity of the quotient rules out zero
in either word. No cancellation or gcd calculation is required. -/
def positivePair (p : Fraction) : Fraction := ⟨p.num * p.den, p.den * p.den⟩

theorem positivePair_spec (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) :
    Represents (positivePair p) s ∧ 0 < (positivePair p).num := by
  have ne : p.den ≠ 0 := by
    intro z
    rw [z, Int.cast_zero, div_zero] at val
    exact hs.ne val
  have hd : 0 < p.den * p.den := mul_self_pos.mpr ne
  have eq : ((p.num * p.den : ℤ) : ℚ) / ((p.den * p.den : ℤ) : ℚ) = s := by
    rw [Int.cast_mul, Int.cast_mul, mul_div_mul_right _ _ (Int.cast_ne_zero.mpr ne), val]
  have pos : 0 < p.num * p.den := by
    apply Int.cast_pos (R := ℚ) |>.mp
    rw [(div_eq_iff (Int.cast_pos.mpr hd).ne').mp eq]
    exact mul_pos hs (Int.cast_pos.mpr hd)
  exact ⟨⟨pos.le, hd, eq⟩, pos⟩

/-- Contiguous subarrays of the materialized diagonal and predecessor copies. -/
def descriptor (a n h : ℕ) : Arrays :=
  ⟨diagonals a n + h, 1, predecessors a n + h, 1⟩

theorem addresses (a n h : ℕ) (j : Fin (n-h)) :
    (descriptor a n h).num j.val = diagonals a n + (Pick.offset h j).val ∧
    (descriptor a n h).den j.val = predecessors a n + (Pick.offset h j).val := by
  simp [descriptor, Arrays.num, Arrays.den, Pick.offset, Nat.add_assoc]

theorem separated (high : 257 ≤ a) (n h : ℕ) :
    PickScan.Apart (descriptor a n h) (n-h) PickLoop.writes := by
  apply PickLoop.separated <;>
    simp only [descriptor, predecessors, diagonals, CacheRAM.targets] <;> omega

theorem pivot (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (h : ℕ) (j : Fin (n-h)) :
    Represents (pivots (cache D X y) h j)
      (Pick.suffixData (gsLengthSq A) h j * (D : ℚ)^2) ∧
    0 < (pivots (cache D X y) h j).num := by
  obtain ⟨before, diag, eq⟩ := AdjCheck.ratio rep full (Pick.offset h j)
  refine ⟨⟨diag.le, before, ?_⟩, diag⟩
  simp only [pivots, Pick.suffixData, eq, ← div_div,
    div_mul_cancel₀ _ (pow_ne_zero 2 ((Int.cast_ne_zero.mpr rep.pos.ne') : (D : ℚ) ≠ 0))]

/-- Every score and both cuts agree, including at ties and outside the
visited range. This implies equality of the entire ordered search. -/
structure Invariant {k : ℕ} (xs : Fin k → ℚ) (s z : ℚ) (n : ℕ) : Prop where
  lower : ∀ i, Pick.lowerCut (fun j => xs j * z) (s*z) n i = Pick.lowerCut xs s n i
  upper : ∀ i, Pick.upperCut (fun j => xs j * z) (s*z) n i = Pick.upperCut xs s n i
  gaps : Pick.gap (fun j => xs j * z) (s*z) n = Pick.gap xs s n
  choice : Pick.choose (fun j => xs j * z) (s*z) n = Pick.choose xs s n

theorem invariant (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hs : 0 < s) (h : ℕ) :
    Invariant (Pick.suffixData (gsLengthSq A) h) s ((D : ℚ)^2) n := by
  have pos := pow_pos (Int.cast_pos (R := ℚ) |>.mpr rep.pos) 2
  have nn (j : Fin (n-h)) : 0 ≤ Pick.suffixData (gsLengthSq A) h j :=
    nonneg_of_mul_nonneg_left (pivot rep full h j).1.nonneg pos
  have cuts (i : ℕ) := PickScan.scale_cuts nn hs.le n i pos
  have gap : Pick.gap (fun j => Pick.suffixData (gsLengthSq A) h j * (D : ℚ)^2)
      (s*(D : ℚ)^2) n = Pick.gap (Pick.suffixData (gsLengthSq A) h) s n := by
    funext i
    rw [Pick.gap, Pick.gap, (cuts i).1, (cuts i).2]
  exact ⟨fun i => (cuts i).1, fun i => (cuts i).2, gap,
    by rw [Pick.choose, Pick.choose, gap]⟩

/-- Strip the scale from the interpretation of the winning record. The
source in memory continues to hold the physically scaled numerator. -/
theorem unscale {k : ℕ} {b : Fin k → Fraction} {d : Arrays} {xs : Fin k → ℚ} {z : ℚ}
    (inv : Invariant xs s z n)
    (ans : PickLoop.Answer b d p (fun j => xs j * z) (s*z) n u) :
    PickLoop.Answer b d p xs s n u := by
  obtain ⟨src, ctrl, saved, range, least, first⟩ := ans
  rw [inv.choice] at saved range first
  rw [inv.gaps] at least first
  refine ⟨src, ctrl, ?_, range, least, first⟩
  obtain ⟨idx, lo, hi, gap, pow⟩ := saved
  rw [inv.lower] at lo
  rw [inv.upper] at hi
  rw [inv.gaps] at gap
  exact ⟨idx, lo, hi, gap, pow⟩

#print axioms positivePair
#print axioms descriptor
#print axioms pivot
#print axioms invariant
#print axioms unscale

end CVPRelease.WindowStep
