import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseCacheRAM

/-!
# Reading the current basis from a Gram cache

The input scale can be kept across changes of basis. Its square cancels
between the two lengths, so each test uses just four integer fields.
-/

namespace CVPRelease.AdjCheck

open CVPBase RationalChart
open GramCore (Data Column)
open GramRebase (Represents cache)
open LevelReuse (Cache)
open Spec (Basis)

variable {m n : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ}

/-- Denominators in the readout are positive even at the initial cut. -/
theorem ratio (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (i : Fin n) :
    let C := cache D X y
    0 < C.before i ∧ 0 < C.entries i i ∧
    gsLengthSq A i = (C.entries i i : ℚ) / ((C.before i : ℚ) * (D : ℚ)^2) := by
  intro C
  have ind := rep.independent full
  have correct := GramInteger.run_correct ind y (le_refl n)
  have pos : 0 < (C.before i : ℚ) :=
    lt_of_lt_of_eq (GramInteger.prefix_pos ind i.isLt.le) (correct.scale_eq i.isLt.le).symm
  have len := correct.lengthSq_eq ind i.isLt.le
  rw [GramInteger.lengthSq, Exact.div_eq, Exact.integer_eq, Exact.integer_eq, rep.square] at len
  change (C.entries i i : ℚ) / (C.before i : ℚ) = _ at len
  refine ⟨Int.cast_pos.mp pos, (correct.pivot i.isLt.le).diagonal_pos ind, ?_⟩
  rw [← div_div, len, mul_div_cancel_left₀ _ (pow_ne_zero _ (Int.cast_ne_zero.mpr rep.pos.ne'))]

/-- The physical copies of the two fields give the same ratio. -/
theorem resident_ratio {a : ℕ} {s : LinftySVP.Algorithm.Memory}
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (mem : CacheRAM.Materialized a (cache D X y) s) (i : Fin n) :
    gsLengthSq A i = (s (CacheRAM.diagonals a n + i.val) : ℚ) /
      ((s (CacheRAM.predecessors a n + i.val) : ℚ) * (D : ℚ)^2) := by
  rw [mem.diag, mem.prev]
  exact (ratio rep full i).2.2

theorem compare_iff (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (i j : Fin n) :
    let C := cache D X y
    C.entries i i * C.before j ≤ 2 * C.entries j j * C.before i ↔
      gsLengthSq A i ≤ 2 * gsLengthSq A j := by
  intro C
  obtain ⟨pi, _, li⟩ := ratio rep full i
  obtain ⟨pj, _, lj⟩ := ratio rep full j
  have sq : 0 < (D : ℚ)^2 := pow_pos (Int.cast_pos.mpr rep.pos) _
  rw [li, lj, ← mul_div_assoc, div_le_div_iff₀ (mul_pos (Int.cast_pos.mpr pi) sq)
    (mul_pos (Int.cast_pos.mpr pj) sq), ← mul_assoc, ← mul_assoc _ (↑(C.before i) : ℚ),
    mul_le_mul_iff_left₀ sq]
  exact_mod_cast Iff.rfl

/-- A zero pair precedes the stream. Only the first comparison uses it. -/
def previous (f : Fin n → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => if h : k < n then f ⟨k,h⟩ else 0

def diag (C : Cache n) (i : Fin n) := C.entries i i

theorem previous_eq (f : Fin n → ℤ) (i : Fin n) :
    previous f (i.val+1) = f i := by
  rw [previous, dite_eq_left i.isLt]

/-- Positive means a strict violation. Doubling is one addition. -/
def gap (C : Cache n) (j : Fin n) :=
  let r := diag C j * previous C.before j.val
  previous (diag C) j.val * C.before j - (r + r)

theorem gap_iff (C : Cache n) (i j : Fin n) (e : j.val = i.val+1) :
    gap C j ≤ 0 ↔ C.entries i i * C.before j ≤ 2 * C.entries j j * C.before i := by
  simp only [gap, e, previous_eq, sub_nonpos, diag, two_mul, add_mul]

/-- Boolean for the first k rows. Each step is evaluated even after rejection
in the machine implementation. Only cuts at most n are used. -/
def scan (C : Cache n) : ℕ → Bool
  | 0 => true
  | k+1 => if h : k < n then scan C k && decide (gap C ⟨k,h⟩ ≤ 0) else false

theorem scan_step (C : Cache n) (j : Fin n) :
    scan C (j.val+1) = (scan C j.val && decide (gap C j ≤ 0)) := by
  rw [scan, dite_eq_left j.isLt]

theorem scan_iff (C : Cache n) {k : ℕ} (hk : k ≤ n) :
    scan C k = true ↔ ∀ j : Fin n, j.val < k → gap C j ≤ 0 := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    rw [scan_step C j, Bool.and_eq_true, decide_eq_true_eq, ih (by omega)]
    constructor
    · rintro ⟨prior,last⟩ l hl
      by_cases eq : l = j
      · exact eq.symm ▸ last
      · apply prior l
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hl) (fun h => eq (Fin.ext h))
    · intro h
      exact ⟨fun l hl => h l (Nat.lt_succ_of_lt hl), h j (Nat.lt_succ_self _)⟩

theorem scan_all (C : Cache n) :
    scan C n = true ↔ ∀ i j : Fin n, j.val = i.val+1 →
      C.entries i i * C.before j ≤ 2 * C.entries j j * C.before i := by
  rw [scan_iff C le_rfl]
  constructor
  · exact fun h i j e => (gap_iff C i j e).mp (h j j.isLt)
  · intro h j hj
    by_cases z : j.val = 0
    · simp [gap,z,previous]
    let i : Fin n := ⟨j.val-1,by omega⟩
    have eq : j.val = i.val+1 := by dsimp [i]; omega
    exact (gap_iff C i j eq).mpr (h i j eq)

/-- Full rank discharges the independence part of the rational checker.
The adjacency part is decided by this scan on the current cache. -/
theorem scan_checked (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) :
    scan (cache D X y) n = Tiny.checked (Tiny.table A) := by
  apply Bool.eq_iff_iff.mpr
  rw [scan_all, Tiny.checked_iff]
  exact ⟨fun h => ⟨full, fun i j e => (compare_iff rep full i j).mp (h i j e)⟩,
    fun h i j e => (compare_iff rep full i j).mpr (h.2 i j e)⟩

#print axioms scan
#print axioms ratio
#print axioms resident_ratio
#print axioms compare_iff
#print axioms scan_checked
end CVPRelease.AdjCheck
