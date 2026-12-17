import ExactCVP.ReleaseSpineBudgetRate

/-!
# The reader on arbitrary independent replay data

The level bound here includes a sentinel level for rank zero and does
not compare the depth to the rank. The input field bounds come from
the deterministic frame certificates, including at losing scales.
-/

namespace CVPRelease.SpineBudget

open CVP.BinaryFiber (Maps)
open SpineLaw (Rows confidence depth)
open InputBounds (W)
open ForestBound (Fits)
open CVP.Parameters (HasRate Cost constant_one)
open LinkRate (rank_rate length_rate scale_rate const_rate mul_zero_rate)
open SvcRate (pow_rate)

variable {p n m d l k L Y i J : ℕ} {v : ℚ} {t : Fin p → ℚ}

def levelLimit (n : ℕ) := 24 * Nat.pow (2*n) 4 + 1

def fieldLimit (n L : ℕ) := 16 * Nat.pow (L+n+W L+W L+levelLimit n+1) 6

/-- Additive coefficient width per forest, independent of list length. -/
def increment (n L : ℕ) := 64 * Nat.pow (L+n+W L+W L+levelLimit n+Nat.pow n 3+1) 7

def coefficients (n L : ℕ) := (n+1) * increment n L

def markLimit (n L : ℕ) := ForestCost.markCap n (8*n+confidence n+5) n (fieldLimit n L)

def tapeUnit (n L : ℕ) := n*n + (markLimit n L + ForestCost.route (levelLimit n))

theorem levelLimit_rate : HasRate (fun n _ => levelLimit n) 0 :=
  (scale_rate 24 (pow_rate (scale_rate 2 rank_rate) 4)).add constant_one

theorem fieldLimit_rate : HasRate fieldLimit 0 :=
  polynomial_rate ((((length_rate.add rank_rate).add InputBounds.W_rate).add
    InputBounds.W_rate).add levelLimit_rate) 16 6

theorem increment_rate : HasRate increment 0 :=
  polynomial_rate (((((length_rate.add rank_rate).add InputBounds.W_rate).add
    InputBounds.W_rate).add levelLimit_rate).add (pow_rate rank_rate 3)) 64 7

theorem coefficients_rate : HasRate coefficients 0 :=
  mul_zero_rate (rank_rate.add constant_one) increment_rate

theorem markLimit_rate : HasRate markLimit 0 := by
  have s := pow_rate rank_rate 3
  have a := ((scale_rate 8 rank_rate).add confidence_rate).add (const_rate 5)
  change HasRate (fun n L => markLimit n L) 0
  simp only [markLimit,ForestCost.markCap,Nat.pow_eq,ScalarBounds.tapeBound_eq]
  exact (mul_zero_rate (s.add (const_rate 2))
    (((scale_rate 2 a).add s).add (const_rate 3))).add
    (mul_zero_rate rank_rate (mul_zero_rate
      (scale_rate (18*3^16) (pow_rate (s.add (const_rate 3)) 2))
      ((fieldLimit_rate.add (scale_rate 4 s)).add (const_rate 42))))

theorem tapeUnit_rate : HasRate tapeUnit 0 :=
  (mul_zero_rate rank_rate rank_rate).add (markLimit_rate.add
    (mul_zero_rate levelLimit_rate ((scale_rate 2 levelLimit_rate).add constant_one)))

theorem index_le (hi : i ≤ Pick.count n) : i ≤ (2*n)^3 := by
  rw [Pick.count_eq, ← Regime.logarithm_eq] at hi
  exact hi.trans (Nat.pow_le_pow_left (logarithm_le n) _)

theorem level_le (hi : i ≤ Pick.count n) : depth n i + 1 ≤ levelLimit n := by
  have le := Nat.mul_le_mul (Nat.mul_le_mul_left 24 (logarithm_le n)) (index_le hi)
  rw [Nat.mul_assoc 24 (2*n), ← pow_succ'] at le
  exact Nat.succ_le_succ ((Nat.sub_le ..).trans le)

/-- Inputs shared by projected and original readers. The rank in the
precision parameter is the original rank even on a strict suffix. -/
structure Fields (n L : ℕ) (B : Spec.Basis p l) (t : Fin p → ℚ) (v : ℚ) (i J : ℕ) : Prop where
  rows : p ≤ L
  cols : l ≤ n
  full : LinearIndependent ℚ B.col
  matrix : ∀ u j, Spine.Fits (W L) (B u j)
  target : ∀ u, Spine.Fits (W L) (t u)
  pos : 0 < v
  scale : Spine.Fits (W L) (Pick.qSq v n i)
  level : J ≤ levelLimit n

section Reader

variable {B : Spec.Basis p (15*d+m)}

theorem width_le (h : Fields n L B t v i J) (hk : k ≤ 15*d+m) :
    RationalReader.width B hk J (Pick.qSq v n i) ≤ fieldLimit n L := by
  apply (LevelBits.width_le h.full h.matrix h.scale J hk).trans
  apply (LevelBits.H_le_sixth ..).trans
  have := h.rows
  have := h.cols
  have := h.level
  rw [fieldLimit, Nat.pow_eq]
  gcongr

/-- Follow the categorical draw, including fallback, and the actual
integer reverse segment. The suffix width is added only once. -/
theorem sample_le (h : Fields n L B t v i J) (hk : k ≤ 15*d+m)
    (xs : Rows (15*d+m-k)) (hx : ∀ y ∈ xs, Fits Y y) :
    let r := SeriesRows.prepare B hk t v n i J xs
    ∀ M x, Fits (Y + increment n L) (r.read M x) := by
  have hn : 15*d+m ≤ n := h.cols
  by_cases hn' : n = 0
  · intro _ _ _ j
    have := j.isLt
    omega
  have hs : 1 ≤ Nat.pow n 3 := Nat.pow_pos (Nat.pos_of_ne_zero hn')
  have add : LevelBits.growth p (15*d+m) (W L) (W L) J (Nat.pow n 3) ≤ increment n L := by
    apply (LevelBits.growth_le_seventh ..).trans
    have := h.rows
    have := h.level
    simp only [increment, Nat.pow_eq]
    gcongr
  unfold SeriesRows.prepare
  split
  · rename_i pos
    intro _ M x
    let Q := Pick.qSq v n i
    let I := RationalReader.input B hk t xs.get ⟨0,pos⟩ J Q
    let w := RationalReader.width B hk J Q
    let s := Nat.pow n 3
    let tab := IntegerTable.build I.score I.nonempty I.variance (ScalarBounds.bits xs.length+s+3)
    let front := Suffix.tapeBits tab (s+2)
    let tail := IntegerReverse.tapeBits k w s
    let idx := Suffix.drawIndex tab ⟨0,pos⟩ (r := s+2) (Scalar.front front tail x)
    have hit := hx _ (List.get_mem xs idx)
    have cert := LevelBits.level_bounds h.full h.matrix h.target
      (RecursiveWidth.window_pos h.pos n i) h.scale M J hk hit.size hs
    have res := (cert.draw (Scalar.back front tail x)).1.polynomial
    exact ForestBound.fits_iff_size.mpr fun j => (res.2.2 j).trans (Nat.add_le_add_left add _)
  · intro _ _ _ _
    exact Nat.two_pow_pos _

theorem prepare (h : Fields n L B t v i J) (hk : k ≤ 15*d+m)
    (xs : Rows (15*d+m-k)) (len : xs.length ≤ ForestCost.rows n (confidence n) (15*d+m-k))
    (hx : ∀ y ∈ xs, Fits Y y) :
    let r := SeriesRows.prepare B hk t v n i J xs
    r.count ≤ markLimit n L ∧ ∀ M x, Fits (Y + increment n L) (r.read M x) := by
  have small := RecursiveWidth.length_bits ((Nat.sub_le _ k).trans h.cols)
    (b := confidence n) len
  refine ⟨(SeriesRows.count B hk t v n i J xs h.pos).trans ?_,sample_le h hk xs hx⟩
  exact ForestCost.markCap_mono n small (hk.trans h.cols) (width_le h hk)

end Reader

/-- Cast only the zero-shear factory. The reader receives the same
ordered list, including the case of a physically empty list. -/
def ReaderBound (n L : ℕ) (u : AuxReader.Factory p m) : Prop :=
  ∀ (B : Spec.Basis p m) (k : ℕ) (hk : k ≤ m) (t : Fin p → ℚ) (v : ℚ) (i J Y : ℕ)
    (xs : Rows (m-k)), Fields n L B t v i J →
    xs.length ≤ ForestCost.rows n (confidence n) (m-k) → (∀ y ∈ xs, Fits Y y) →
    let r := u B k hk t v n i J xs
    r.bits ≤ markLimit n L ∧ ∀ x, Fits (Y + increment n L) (r.sample x)

theorem aux_reader (p m n L : ℕ) : ReaderBound n L (AuxReader.erase p m) := by
  have raw : ReaderBound n L (AuxReader.raw p m) := by
    intro B k hk t v i J Y xs fields len fit
    have r := prepare fields hk xs len fit
    exact ⟨r.1,r.2 (RationalReader.blanks 0 m)⟩
  have transport {s u : ℕ} (e : s = u) {reader : AuxReader.Factory p s}
      (h : ReaderBound n L reader) :
      ReaderBound n L (Eq.mp (congrArg (AuxReader.Factory p) e) reader) := by
    subst u
    exact h
  exact transport (Nat.zero_add m) raw

end CVPRelease.SpineBudget
