import ExactCVP.ReleaseRectSetup
import ExactCVP.ReleaseGroupCredit
import ExactCVP.ReleaseLinkRate

/-!
# Source widths and the debit of a resident rectangle

The two ID maps can have different lengths and unrelated orders.  The
bounds below inspect the original coefficient table, including unused
rows, and the two cleared targets before any projection.
-/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Schedule Cost HasRate block)
open LinkRate (const_rate mul_zero_rate rank_rate)
open RectSetup (rowWidth coeffWidth)
open Spec (Basis Coeff)
open Twice (Pair prepare selectPairs)

variable {m n a b v q g w : ℕ} {c : Schedule}
  {C : Twice.Cleared m n} {R : Twice.Tables n a b v} {D : RecoverRows.Arrays n a b q}
  {h : Coeff n}

/-- The four independent cardinalities. Only their binary sizes enter the unit cost. -/
structure Counts (c : Schedule) (n a b v q : ℕ) : Prop where
  mid : a ≤ Meter.limit c n
  diff : b ≤ Meter.limit c n
  other : v ≤ Meter.limit c n
  source : q ≤ Meter.limit c n

/-- A common width for the three projected tables, in magnitude bits. -/
def projected (n g w : ℕ) := n + g + w + 3

theorem sourceBits (ids : RecoverRows.Represents D R) (words : RecoverRows.Width D R h w) :
    R.SourceBits w := by
  refine ⟨fun i => ?_, fun j => ?_, words.other⟩
  · rw [← ids.mid]
    exact ⟨words.x _, words.x _⟩
  · rw [← ids.diff]
    exact ⟨words.x _, words.x _⟩

theorem coeffWidth_le (words : RecoverRows.Width D R h w) : coeffWidth D R h ≤ w := by
  unfold coeffWidth
  exact max_le ((Incumbent.tableWidth_le _).mpr words.x)
    (max_le ((Incumbent.tableWidth_le _).mpr words.other)
      ((Incumbent.tableWidth_le _).mpr fun _ => words.shift))

theorem rowWidth_le (data : C.Bounded g) (shift : Twice.Fits w h) (rows : R.SourceBits w) :
    rowWidth C R h ≤ projected n g w := by
  have rank : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold rowWidth projected
  apply Incumbent.rowWidth_le.mpr
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · exact (Twice.Cleared.W'_size data shift (rows.mid i).1 (rows.mid i).2 j).trans (by omega)
  · exact (Twice.Cleared.Z'_size data (rows.diff i).1 (rows.diff i).2 j).trans (by omega)
  · exact (Twice.Cleared.V'_size data shift (rows.other i) j).trans (by omega)

theorem widths (data : C.Bounded g) (ids : RecoverRows.Represents D R)
    (words : RecoverRows.Width D R h w) :
    rowWidth C R h ≤ projected n g w ∧ coeffWidth D R h ≤ w :=
  ⟨rowWidth_le data words.shift (sourceBits ids words), coeffWidth_le words⟩

/-- Optional entry directly from rational data, without a placement
restriction on the two target arrays. Only the original target and
basis denominators occur in the product used by `Twice.prepare`. -/
def cleared (n m l : ℕ) := l + (1 + m * (l + (1 + n * l)))

theorem prepare_bounded (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) {l : ℕ}
    (matrix : ∀ i j, (A i j).num.natAbs.size ≤ l ∧ (A i j).den.size ≤ l)
    (target : ∀ i, (t i).den.size ≤ l)
    (first : ∀ i, (t₁ i).num.natAbs.size ≤ l)
    (second : ∀ i, (t₂ i).num.natAbs.size ≤ l) :
    (prepare A t t₁ t₂).Bounded (cleared n m l) := by
  have den : (CVPBase.Distance.denominator A t).size ≤ 1 + m * (l + (1 + n * l)) := by
    apply (CVPBase.Distance.denominator_size A t).trans
    have row (i : Fin m) : (∑ j, (A i j).den.size) ≤ n * l := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (matrix i j).2))
    apply Nat.add_le_add_left
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Nat.add_le_add (target i) (Nat.add_le_add_left (row i) 1))
  simp only [prepare, Twice.inputDen_eq]
  exact ⟨fun i j => (CVPBase.Distance.clear_size ..).trans (Nat.add_le_add (matrix i j).1 den),
    fun i => (CVPBase.Distance.clear_size ..).trans (Nat.add_le_add (first i) den),
    fun i => (CVPBase.Distance.clear_size ..).trans (Nat.add_le_add (second i) den)⟩

theorem cleared_rate {M L : Cost} (hm : HasRate M 0) (hl : HasRate L 0) :
    HasRate (fun n j => cleared n (M n j) (L n j)) 0 :=
  hl.add ((const_rate 1).add (mul_zero_rate hm
    (hl.add ((const_rate 1).add (mul_zero_rate rank_rate hl)))))

theorem projected_rate {G W : Cost} (hg : HasRate G 0) (hw : HasRate W 0) :
    HasRate (fun n j => projected n (G n j) (W n j)) 0 :=
  ((rank_rate.add hg).add hw).add (const_rate 3)

/-- This is the quantity in word 137 of the physical online debit. -/
def debit (c : Schedule) (n v a b : ℕ) :=
  let N := Nat.pow 2 (block n)
  Meter.tile c n * (CVP.BlockSearch.blocks a N * CVP.BlockSearch.blocks b N *
    CVP.BlockSearch.blocks v N)

theorem debit_eq (c : Schedule) (n v a b : ℕ) :
    debit c n v a b = Meter.tile c n * TileCount.volume n v (a,b) := rfl

theorem schedule_eq (n a b v : ℕ) :
    (Split.schedule a b v (2^block n)).length = TileCount.volume n v (a,b) :=
  Split.schedule_length ..

theorem debit_pos (c : Schedule) (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    0 < debit c n v a b := by
  have shape : ScheduleRAM.Positive a b v (2^block n) := ⟨ha, hb, hv, Nat.two_pow_pos _⟩
  rw [debit_eq, ← schedule_eq, ← ScheduleRAM.count_eq]
  exact Nat.mul_pos (Nat.two_pow_pos _) shape.count_pos

theorem online_eq (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (c : Schedule)
    (h : Coeff n) (v : ℕ) (raw : List (Pair n)) (key : Coeff n) :
    let dims := GroupCredit.dimensions A t t₁ t₂ h raw key
    OnlineLimit.debit A t t₁ t₂ c h v raw key = debit c n v dims.1 dims.2 := rfl

theorem group_counts (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h key : Coeff n)
    {raw : List (Pair n)} (pairs : raw.length ≤ Meter.limit c n)
    (ys : v ≤ Meter.limit c n) (xs : q ≤ Meter.limit c n) :
    let dims := GroupCredit.dimensions A t t₁ t₂ h raw key
    Counts c n dims.1 dims.2 v q :=
  ⟨(GroupCredit.count_le _ raw key).trans pairs, (GroupCredit.count_le _ raw key).trans pairs,
    ys, xs⟩

#print axioms projected
#print axioms cleared
#print axioms debit
#print axioms sourceBits
#print axioms rowWidth_le
#print axioms coeffWidth_le
#print axioms debit_eq
#print axioms schedule_eq
#print axioms widths
#print axioms prepare_bounded
#print axioms cleared_rate
#print axioms projected_rate
#print axioms debit_pos
#print axioms online_eq
#print axioms group_counts

end CVPRelease.RectEnvelope
