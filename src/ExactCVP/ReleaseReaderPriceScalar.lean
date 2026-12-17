import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseEmitCast
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseRecursiveWidth

/-!
# A common price for the reader and its bit reservation

The two arguments are the original rank and wire length. The counter
contributes its binary length, even when the table has exponentially
many rows. Each of the three signed fields gets a sign bit.
-/

namespace CVPRelease.ReaderPrice

open CVP.Parameters (HasRate constant_one)
open LinkRate (rank_rate length_rate scale_rate const_rate)
open InputBounds (W)
open SpineLaw (Table confidence erase read reindex)
open SpineBudget (Fields Signed coefficients levelLimit markLimit)
open ScalarBounds (bits ratBits)
open EndLeaf (Request)
open HeadRate (readerSize)

/-- One allowance for the sum of the actual reader size and the number
of random bits requested by that reader. -/
def price (n L : ℕ) : ℕ :=
  L + n + n + Nat.pow (2*n) 3 + levelLimit n + (W L + 1) + (W L + 1) +
    (8*n + confidence n + 5) + (coefficients n L + 1) + markLimit n L

theorem price_rate : HasRate price 0 := by
  have idx := SvcRate.pow_rate (scale_rate 2 rank_rate) 3
  have word := InputBounds.W_rate.add constant_one
  have len := ((scale_rate 8 rank_rate).add SpineBudget.confidence_rate).add (const_rate 5)
  have shape := (((length_rate.add rank_rate).add rank_rate).add idx).add
    SpineBudget.levelLimit_rate
  exact ((((shape.add word).add word).add len).add
    (SpineBudget.coefficients_rate.add constant_one)).add SpineBudget.markLimit_rate

variable {p n d r k l L Y : ℕ} {q : Request d r p k}

/-- The individual summands refer to the given request, including the
unscaled rational, the actual rescaled variance and the real child scan. -/
structure Estimate (n L : ℕ) (q : Request d r p k) : Prop where
  ambient : p ≤ L
  rank : 15*d+r ≤ n
  original : q.nOrig = n
  index : q.i ≤ Nat.pow (2*n) 3
  level : q.J ≤ levelLimit n
  input : LevelBits.inputWidth q.A q.t ≤ W L
  variance : ratBits q.Q ≤ W L
  rescaled : ratBits q.base.variance ≤ W L
  counter : bits q.xs.length ≤ 8*n + confidence n + 5
  child : EndLeaf.childWidth q.base ≤ coefficients n L
  marks : q.reader.count ≤ markLimit n L

theorem Estimate.total (s : Estimate n L q) : readerSize q + q.reader.count ≤ price n L := by
  have shape := Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add s.ambient s.rank) s.original.le) s.index) s.level
  have input := Nat.add_le_add (Nat.add_le_add shape (Nat.succ_le_succ s.input))
    (Nat.succ_le_succ s.variance)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add input s.counter)
    (Nat.succ_le_succ s.child)) s.marks

theorem Estimate.size (s : Estimate n L q) : readerSize q ≤ price n L :=
  (Nat.le_add_right ..).trans s.total

theorem Estimate.count (s : Estimate n L q) : q.reader.count ≤ price n L :=
  (Nat.le_add_left ..).trans s.total

theorem Estimate.both (s : Estimate n L q) :
    readerSize q ≤ price n L ∧ q.reader.count ≤ price n L := ⟨s.size,s.count⟩

/-- Replacing the shear key cannot change either observation. -/
theorem Estimate.keyed (s : Estimate n L q) (M : CVP.BinaryFiber.Maps (15*d) r) :
    Estimate n L (TreeHead.keyed q M) :=
  ⟨s.ambient,s.rank,s.original,s.index,s.level,s.input,s.variance,s.rescaled,
    s.counter,s.child,s.marks⟩

/-- The integer interval is open at both ends. In particular a zero-bit
word can only be zero, and a negative word is charged by its magnitude. -/
def InRange (Y : ℕ) (v : ℤ) : Prop :=
  -Int.ofNat (Nat.pow 2 Y) < v ∧ v < Int.ofNat (Nat.pow 2 Y)

theorem range_iff {v : ℤ} : InRange Y v ↔ v.natAbs.size ≤ Y := by
  rw [InRange, ← abs_lt, Nat.size_le, ← Int.natCast_natAbs]
  exact Int.ofNat_lt

/-- Scalar bound on any signed child interval. No law of the input rows,
drawn tape, or geometric quality of the matrix is needed here. -/
theorem raw (orig : q.nOrig = n) (h : Fields n L q.A q.t q.Q q.i q.J)
    (scale : Spine.Fits (W L) q.Q) (idx : q.i ≤ Pick.count n)
    (len : q.xs.length ≤ ForestCost.rows n (confidence n) (15*d+r-k))
    (small : Y ≤ coefficients n L)
    (interval : ∀ x ∈ q.xs, ∀ j, InRange Y (x j)) : Estimate n L q := by
  subst n
  have fit : ∀ x ∈ q.xs, ForestBound.Fits Y x :=
    fun x hx => ForestBound.fits_iff_size.mpr fun j => range_iff.mp (interval x hx j)
  have child : EndLeaf.childWidth q.base ≤ coefficients q.nOrig L := HeadRate.child_iff.mpr
    (fun i j => ((fit _ (List.get_mem q.xs i)).size j).trans small)
  have prep := SpineBudget.prepare h q.hk q.xs len fit
  exact ⟨h.rows,h.cols,rfl,SpineBudget.index_le idx,h.level,
    LevelBits.inputWidth_le_iff.mpr ⟨h.matrix,h.target⟩,CenterBits.fits_iff.mp scale,
    CenterBits.fits_iff.mp h.scale,RecursiveWidth.length_bits ((Nat.sub_le ..).trans h.cols) len,
    child,prep.1⟩

/-- Transferring the stored signed words through an arbitrary equality
of child ranks preserves the list order and all coordinate bounds. -/
theorem reindexed {z : Table} (e : k = l) (signed : Signed Y z) :
    ∀ x ∈ reindex e (read l z), ∀ j, InRange Y (x j) := by
  intro x hx j
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact range_iff.mpr ((signed.read l y hy).size (Fin.cast e j))

/-- The raw table can also be specified by the exact ordered rows on the
wire. This form admits multiple successive changes of column numbering. -/
theorem raw_signed {z : Table} (orig : q.nOrig = n)
    (h : Fields n L q.A q.t q.Q q.i q.J) (scale : Spine.Fits (W L) q.Q)
    (idx : q.i ≤ Pick.count n) (rows : erase q.xs = z)
    (len : z.length ≤ ForestCost.rows n (confidence n) (15*d+r-k))
    (small : Y ≤ coefficients n L) (signed : Signed Y z) : Estimate n L q := by
  subst z
  rw [erase,List.length_map] at len
  apply raw orig h scale idx len small
  have fit := signed.read (15*d+r-k)
  rw [SpineLaw.read_erase] at fit
  exact fun x hx j => range_iff.mpr ((fit x hx).size j)

#print axioms price
#print axioms InRange
#print axioms price_rate
#print axioms Estimate.total
#print axioms Estimate.keyed
#print axioms range_iff
#print axioms raw
#print axioms reindexed
#print axioms raw_signed

end CVPRelease.ReaderPrice
