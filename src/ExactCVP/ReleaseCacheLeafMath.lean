import ExactCVP.ReleaseLeafPorts
import ExactCVP.ReleaseVarianceRAM
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseAdjCheck

/-! # Reading the current integer cache at any positive common scale -/

namespace CVPRelease.CacheLeaf

open Spec (Basis)
open CVP.BinaryFiber CVPBase RationalChart
open GramCore (Data Column dot_eq)
open GramRebase (Represents cache)
open LevelReuse (divisor initial entry square row variance words rows widths)
open RSA.RAM.Lib (qw)

variable {m n d r c : ℕ} {D : ℤ} {y : Column m} {t : Fin m → ℚ}

/-- The supplied scale occurs twice in a squared length. Coordinates and
coefficients already cancel it against the diagonal of the same row. -/
theorem raw {X : Data m n} {A : Basis m n}
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (i : Fin n) :
    let C := cache D X y
    let e := C.entries i i
    0 < C.denominator ∧ 0 < C.before i ∧ 0 < e ∧
    (e : ℚ) / (C.before i * (C.denominator : ℚ)^2) = gsLengthSq A i ∧
    (C.target i : ℚ) / e = gsCoordinate A i t ∧
    ∀ j, (C.entries i j : ℚ) / e = gsCoeff A i j := by
  obtain ⟨before, diag, len⟩ := AdjCheck.ratio rep full i
  have h := rep.read full
  exact ⟨rep.pos, before, diag, len.symm, h.rhs i, h.data.ratio i⟩

variable {X : Data m (15*d+r)} {A : Basis m (15*d+r)}
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (M : Maps (15*d) r) (J : ℕ)
include rep full

/-- Apply the integer shear before dividing. The dot uses every column,
including those beyond the requested cut. -/
theorem read (i j : Fin (15*d+r)) :
    let C := cache D X y
    let B := levelMatrix A M J
    0 < divisor C M J i ∧
    initial C M J i = gsCoordinate B i t ∧
    entry C M J i j = gsCoeff B i j ∧
    square C M J i = gsLengthSq B i := by
  intro C B
  obtain ⟨_, _, pos, len, cen, coeff⟩ := raw rep full i
  have delta : 0 < Shear.T M J i i := by
    rw [Shear.T_diag]
    exact Shear.factor_pos _ _
  refine ⟨mul_pos pos delta, ?_, ?_, ?_⟩
  · rw [initial, LevelReuse.div_eq, divisor, Int.cast_mul, ← div_div, cen]
    exact (LevelReuse.transformed M J i t).symm
  · dsimp only [B]
    rw [gsCoeff, LevelReuse.transformed, levelMatrix_eq, LevelReuse.coeff_mul,
      entry, LevelReuse.div_eq, divisor, Int.cast_mul, ← div_div, dot_eq,
      Int.cast_sum, Finset.sum_div]
    refine congrArg (· / (Shear.T M J i i : ℚ)) (Finset.sum_congr rfl (fun k _ => ?_))
    rw [Int.cast_mul, mul_div_right_comm, coeff]
  · rw [level_gsLengthSq, ← len, square, LevelReuse.div_eq, Int.cast_mul, Int.cast_mul,
      Int.cast_mul, Int.cast_mul, pow_two, pow_two, mul_div_assoc]

theorem scalar (i : Fin (15*d+r)) :
    let C := cache D X y
    let B := levelMatrix A M J
    0 < divisor C M J i ∧ initial C M J i = gsCoordinate B i t ∧
    row C M J i = CenterBits.laterRow i (gsCoeff B i) ∧ square C M J i = gsLengthSq B i := by
  obtain ⟨pos, center, _, len⟩ := read rep full M J i i
  refine ⟨pos, center, ?_, len⟩
  funext j
  rw [row, CenterBits.laterRow, (read rep full M J i j).2.2.1]

theorem words_eq (i : Fin (15*d+r)) :
    let B := levelMatrix A M J
    words (cache D X y) M J i =
      CenterRAM.rowWords (gsCoordinate B i t) (CenterBits.laterRow i (gsCoeff B i)) := by
  obtain ⟨_, center, later, _⟩ := scalar rep full M J i
  rw [words, center, later]

variable (cut : c ≤ 15*d+r) (Q : ℚ)

theorem widths_eq :
    widths (cache D X y) M J cut Q = levelWidthSq A M J cut Q := by
  funext i
  rw [widths, variance, Exact.div_eq, (scalar rep full M J _).2.2.2,
    levelWidthSq, widthSq_eq]

theorem fields_positive (i : Fin c) :
    let x := VarianceRAM.fields (cache D X y) M J cut Q
    0 < x.D ∧ 0 < x.d i ∧ 0 < x.e i ∧ 0 < x.delta i ∧ 0 < x.den i := by
  intro x
  obtain ⟨hD, hd, he, _⟩ := raw rep full (i.castLE cut)
  have hs : 0 < x.delta i := by
    simp only [x, VarianceRAM.fields, Shear.T_diag]
    exact Shear.factor_pos _ _
  exact ⟨hD, hd, he, hs, mul_pos (mul_pos (mul_pos (Int.natCast_pos.mpr Q.den_pos) hs) hs) he⟩

theorem fields_q :
    (VarianceRAM.fields (cache D X y) M J cut Q).q = levelWidthSq A M J cut Q :=
  (VarianceRAM.fields_q ..).trans (widths_eq rep full M J cut Q)

/-- Even the running maximum at an intermediate scan index is independent
of both the chosen common scale and the binary map. -/
theorem peak_prefix (N : Maps (15*d) r) (j : ℕ) :
    (VarianceRAM.fields (cache D X y) M J cut Q).peak j =
      RationalReader.maximum (fun i : Fin c =>
        if i.val < j then ScalarBounds.ratBits (levelWidthSq A N J cut Q i) else 0) := by
  rw [VarianceRAM.fields_independent _ M N, VarianceRAM.Data.peak, fields_q rep full]

theorem peak :
    (VarianceRAM.fields (cache D X y) M J cut Q).peak c = RationalReader.width A cut J Q := by
  rw [← VarianceRAM.prepared_peak M J cut Q t full, VarianceRAM.Data.peak_full,
    VarianceRAM.Data.peak_full, fields_q rep full, VarianceRAM.prepared_q M J cut Q t full]

/-- Equality after rational normalization. Neither the integer fields
nor their bit sizes need to agree. -/
theorem normalized :
    rows (cache D X y) M J cut = rows (LevelReuse.prepare A t) M J cut ∧
    widths (cache D X y) M J cut Q = widths (LevelReuse.prepare A t) M J cut Q := by
  constructor
  · unfold rows
    exact congrArg List.flatten (congrArg List.ofFn (funext fun i =>
      (words_eq rep full M J (i.rev.castLE cut)).trans
        (LevelReuse.words_eq M J t full _).symm))
  · rw [widths_eq rep full, LevelReuse.widths_eq M J t full]

omit rep full in
/-- The two physical tables for an arbitrary request. The reverse row
order and the increasing width order are compared as lists of signed words. -/
theorem arrays {q : EndLeaf.Request d r m c} (h : Represents X y D q.A q.t)
    (ind : LinearIndependent ℚ q.A.col) :
    let C := cache D X y
    ShearRAM.tableWords C (Shear.T q.M q.J) q.hk = q.base.leaf.problem.rows ∧
    (List.ofFn fun i => qw ((VarianceRAM.fields C q.M q.J q.hk q.base.variance).q i)).flatten =
      q.base.leaf.problem.widths := by
  intro C
  obtain ⟨hr, hw⟩ := normalized h ind q.M q.J q.hk q.base.variance
  obtain ⟨er, ew⟩ := EndLeaf.cache_arrays (c := q.base) ind
  rw [ShearRAM.table_eq_rows, VarianceRAM.fields_q]
  exact ⟨hr.trans er.symm, (congrArg (fun f : Fin c → ℚ =>
    (List.ofFn fun i => qw (f i)).flatten) hw).trans ew.symm⟩

#print axioms raw
#print axioms read
#print axioms peak_prefix
#print axioms arrays

end CVPRelease.CacheLeaf
