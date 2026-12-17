import ExactCVP.ReleaseCachePriceGram

/-! # Projection and all the physical cache fields -/

namespace CVPRelease.CachePrice

open GramCore (Data Column run dot)
open GramRebase (cache scale)
open LinftySVP.Algorithm (bits bits_mul_bound)
open PickScan (Fraction)
open LayerCache (columns rhs current)

variable {m n k b j : ℕ} {X : Data m n} {y : Column m} {D : ℤ} {p : Fraction}

/-- A single bound for residual coordinates and prefix determinants. -/
def gram (b : ℕ) := GramActual.field b b b

/-- Includes both the cleared scale and any full or partial dot product
between a frozen column and an original column or target. -/
def fields (b : ℕ) := 2 * gram b + b

theorem le_gram (b : ℕ) : b ≤ gram b := by
  rw [gram, GramActual.field_eq]
  exact Nat.le_add_right ..

theorem le_fields (b : ℕ) : b ≤ fields b := Nat.le_add_left ..

theorem Sizes.residual (h : Sizes b X y D) (hk : k ≤ n) (hj : k ≤ j) :
    let s := run X y k
    bits s.denom ≤ gram b ∧ Edge.Fits (gram b) (GramRAM.column s.cols s.target j) := by
  have small := basisBits_iff.mp h.packed
  rcases regular_or_zero X y hk with ind | ⟨hd, ht, hc⟩
  · have fit := GramInteger.run_bounded (B := b) ind
      (fun i => small.1 (i.castLE hk)) (small.col j) k
    have hm := h.rows
    have hn := hk.trans h.rank
    have le : GramInteger.storeBits m k b ≤ gram b := by
      rw [gram, GramActual.field_eq]
      refine le_trans ?_ (Nat.le_add_left ..)
      rw [GramInteger.storeBits_eq, GramInteger.storeBits_eq]
      gcongr
    obtain ⟨den, _, col⟩ := prefix_run X y hk hj le_rfl
    dsimp only
    rw [den, col]
    exact ⟨fit.denom.trans le, fun i => (fit.target i).trans le⟩
  · dsimp only
    rw [hd, GramRAM.column]
    refine ⟨Nat.zero_le _, ?_⟩
    split
    · rename_i lt
      rw [hc ⟨j,lt⟩ hj]
      exact fun _ => Nat.zero_le _
    · rw [ht]
      exact fun _ => Nat.zero_le _

theorem Sizes.pivot (h : Sizes b X y D) (i : Fin n) :
    Edge.Fits (gram b) ((run X y n).cols i) := by
  rw [GramInteger.run_frozen X y (j := i) le_rfl i.isLt.le]
  have u := (h.residual i.isLt.le le_rfl).2
  rw [GramRAM.column, dite_eq_left i.isLt] at u
  exact u

theorem Sizes.pairing (h : Sizes b X y D) (i : Fin n) {v : Column m} (hv : Edge.Fits b v) :
    bits (dot ((run X y n).cols i) v) ≤ fields b := by
  have H := GramRAM.dot_bits (h.pivot i) (fun r => (hv r).trans (le_gram b))
  exact H.trans (Nat.add_le_add_left ((Setup.size_self m).trans h.rows) _)

/-- The first predecessor is one. Every other predecessor is a diagonal
pairing in the same finished table. -/
theorem Sizes.before (h : Sizes b X y D) (hk : k ≤ n) :
    bits (GramInteger.scale X (run X y n) k hk) ≤ fields b := by
  cases k with
  | zero =>
    rw [GramInteger.scale, show bits (1 : ℤ) = 1 from rfl, fields]
    unfold gram GramActual.field
    omega
  | succ k => exact h.pairing ⟨k,hk⟩ ((basisBits_iff.mp h.packed).1 _)

/-- This also controls the fields not scanned by the descent. -/
theorem Sizes.cache (h : Sizes b X y D) :
    let C := GramRebase.cache D X y
    Edge.FitsTable (fields b) C.entries ∧ Edge.Fits (fields b) C.target ∧
      Edge.Fits (fields b) C.before ∧ bits C.denominator ≤ b := by
  have small := basisBits_iff.mp h.packed
  exact ⟨fun i j => h.pairing i (small.1 j), fun i => h.pairing i small.2,
    fun i => h.before i.isLt.le, h.scale⟩

theorem Sizes.cacheBits (h : Sizes b X y D) :
    AdjCheck.cacheBits (GramRebase.cache D X y) ≤ fields b :=
  AdjCheck.cacheBits_le.mpr ⟨fun i => h.cache.1 i i, h.cache.2.2.1⟩

theorem Sizes.inputBits (h : Sizes b X y D) (raw : Raw b p) :
    WindowStep.inputBits (GramRebase.cache D X y) p ≤ fields b :=
  max_le h.cacheBits (max_le (h.scale.trans (le_fields _))
    (max_le (raw.num.trans (le_fields _)) (raw.den.trans (le_fields _))))

/-- The stored integer suffix at *any* offset. For an offset beyond n
the target and determinant are stable and there are no suffix columns. -/
theorem Sizes.project (h : Sizes b X y D) (k : ℕ) :
    Sizes (fields b) (columns X y k) (rhs X y k) (GramRebase.scale X y D k) := by
  have le : gram b ≤ fields b := by unfold fields; omega
  have last : bits (run X y k).denom ≤ gram b ∧ Edge.Fits (gram b) (rhs X y k) := by
    have aux (l : ℕ) (hl : l ≤ n) :
        bits (run X y l).denom ≤ gram b ∧ Edge.Fits (gram b) (run X y l).target := by
      have u := h.residual hl hl
      dsimp only at u
      rw [GramRAM.column, dite_eq_right (lt_irrefl n)] at u
      exact u
    rcases le_total k n with hk | hk
    · exact aux k hk
    · rw [rhs, GramInteger.run_stable X y hk]
      exact aux n le_rfl
  refine ⟨h.rows.trans (le_fields _), ((Nat.sub_le ..).trans h.rank).trans (le_fields _),
    basisBits_iff.mpr ⟨?_,fun r => (last.2 r).trans le⟩,
    (bits_mul_bound ..).trans (Nat.add_le_add (last.1.trans (by omega)) h.scale)⟩
  intro i r
  let a := Pick.offset k i
  have low : k ≤ a.val := Nat.le_add_right ..
  have u := (h.residual (low.trans a.isLt.le) low).2
  rw [GramRAM.column, dite_eq_left a.isLt] at u
  exact (u r).trans le

theorem Sizes.current (h : Sizes b X y D) (raw : Raw b p) (k : ℕ) :
    WindowStep.inputBits (LayerCache.current X y D k) p ≤ fields (fields b) :=
  (h.project k).inputBits (raw.mono (le_fields b))

#print axioms gram
#print axioms fields
#print axioms Sizes.cache
#print axioms Sizes.inputBits
#print axioms Sizes.project
#print axioms Sizes.current

end CVPRelease.CachePrice
