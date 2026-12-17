import ExactCVP.ReleaseFreshHead
import ExactCVP.ReleaseTreeHead
import ExactCVP.ReleaseForestCost
import ExactCVP.ReleaseLevelBits
import ExactCVP.ReleaseRecursiveWidth
import ExactCVP.ReleaseCacheLeaf
import ExactCVP.ReleaseLinkRate

/-! # Widths before the random draw

The rational input and the child list are measured componentwise. The
integer chart is bounded via the actual cleared columns and the final
fraction-free table. All estimates allow rectangular and empty arrays.
-/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args keyed)
open ScalarBounds (ratBits)
open CVP.BinaryFiber (Maps)

variable {d r D c b W V Y : ℕ} {q : Request d r D c}

/-- The scale is measured before the dyadic change of variance. -/
def varianceBound (V n i : ℕ) := V + 2*n*(24*i)

theorem variance_le (h : ratBits q.Q ≤ V) :
    ratBits q.base.variance ≤ varianceBound V q.nOrig q.i := by
  have ell : CVP.Parameters.ell q.nOrig ≤ 2*q.nOrig :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  apply CenterBits.fits_iff.mp
  apply (CenterBits.fits_iff.mpr h).rescale
  · change (Pick.N q.nOrig) ^ (24*q.i) ≤ 2 ^ (2*q.nOrig*(24*q.i))
    rw [Pick.N_eq, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ell)
  · exact Nat.pow_pos (by decide)

/-- The exact input scan is also bounded by the signed wire length. -/
theorem input_le_wire (A : Spec.Basis D r) (t : Fin D → ℚ) :
    LevelBits.inputWidth A t ≤ (Spec.cvpBits A t).length := by
  have h := Wire.cvpBits_bounds A t
  exact LevelBits.inputWidth_le_iff.mpr
    ⟨fun i j => CenterBits.fits_iff.mpr (ScalarBounds.ratBits_le.mpr (h.matrix i j)),
     fun i => CenterBits.fits_iff.mpr (ScalarBounds.ratBits_le.mpr (h.target i))⟩

theorem child_iff : EndLeaf.childWidth q.base ≤ Y ↔
    ∀ i : Fin q.xs.length, ∀ j, ((q.xs.get i) j).natAbs.size ≤ Y :=
  EndLeaf.childWidth_iff

/-- Increasing any of the five preliminary caps is sound for every key. -/
theorem field_le {p n L : ℕ} (hp : D ≤ p) (hn : 15*d+r ≤ n)
    (hw : LevelBits.inputWidth q.A q.t ≤ W) (hv : ratBits q.Q ≤ V) (hl : q.J ≤ L)
    (M : Maps (15*d) r) :
    EndLeaf.fieldWidth (keyed q M).base ≤
      LevelBits.H p n W (varianceBound V q.nOrig q.i) L :=
  LevelBits.H_mono hp hn hw (variance_le hv) hl

/-- Only the first c integer lines and their targets enter the price.
This identifies the finite supremum in TreeHead with the executable
prefix scan used by CacheLeaf. -/
theorem cache_eq (q : Request d r D c) :
    TreeHead.Cached.cacheBits q = CacheLeaf.rowBits (LevelReuse.prepare q.A q.t) q.hk := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    have h := LevelBits.maximum_le_iff.mp
      (le_refl (CacheLeaf.rowBits (LevelReuse.prepare q.A q.t) q.hk)) i
    obtain ⟨t,e⟩ := max_le_iff.mp h
    apply max_le
    · rw [ScalarBounds.bits_eq_size] at t
      exact t
    · apply Finset.sup_le
      intro j _
      have h := LevelBits.maximum_le_iff.mp e j
      rw [ScalarBounds.bits_eq_size] at h
      exact h
  · apply LevelBits.maximum_le_iff.mpr
    intro i
    obtain ⟨e,t⟩ := TreeHead.Cached.cache_fits q i
    refine max_le ?_ (LevelBits.maximum_le_iff.mpr fun j => ?_)
    · rw [ScalarBounds.bits_eq_size]
      exact t
    · rw [ScalarBounds.bits_eq_size]
      exact e j

/-- No matrix-dependent scan. The products use the original columns
and the stored Gram columns at stage n. -/
theorem cache_le_wire (full : LinearIndependent ℚ q.A.col)
    (hw : (Spec.cvpBits q.A q.t).length ≤ W) :
    TreeHead.Cached.cacheBits q ≤
      GramRAM.dotWidth (GramActual.field D (15*d+r) W) D := by
  have small := (CacheRAM.wire_small q.A q.t).widen hw
  have pivot := GramActual.fits (GramScale.independent q.A q.t full) small (15*d+r)
  have old := small.widen (show W ≤ GramActual.field D (15*d+r) W by
    rw [GramActual.field_eq]
    exact Nat.le_add_right ..)
  apply Finset.sup_le
  intro i _
  have column := pivot.2.1 (i.castLE q.hk)
  exact max_le (GramRAM.dot_bits column old.2)
    (Finset.sup_le fun j _ => GramRAM.dot_bits column (old.1 j))

/-- Common upper bounds on the individual lengths allow a caller
to use the same polynomial at many levels. -/
structure ReaderSize (q : Request d r D c) (b : ℕ) : Prop where
  ambient : D ≤ b
  rank : 15*d+r ≤ b
  orig : q.nOrig ≤ b
  index : q.i ≤ b
  level : q.J ≤ b
  wire : LevelBits.inputWidth q.A q.t ≤ b
  scale : ratBits q.Q ≤ b
  children : q.xs.length.size ≤ b
  words : EndLeaf.childWidth q.base ≤ b

def fieldBound (b : ℕ) := 16 * Nat.pow (4*b + varianceBound b b b + 1) 6

def cacheBound (b : ℕ) := 2 * GramActual.field b b (4*Nat.pow (b+1) 3) + b

theorem ReaderSize.field (s : ReaderSize q b) : EndLeaf.fieldWidth q.base ≤ fieldBound b := by
  have v : varianceBound b q.nOrig q.i ≤ varianceBound b b b := by
    unfold varianceBound
    gcongr
    · exact s.orig
    · exact s.index
  refine (LevelBits.H_mono s.ambient s.rank s.wire ((variance_le s.scale).trans v)
    s.level).trans ((LevelBits.H_le_sixth ..).trans ?_)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem ReaderSize.cache (s : ReaderSize q b) (full : LinearIndependent ℚ q.A.col) :
    TreeHead.Cached.cacheBits q ≤ cacheBound b := by
  obtain ⟨ha,ht⟩ := LevelBits.inputWidth_le_iff.mp s.wire
  have w := Wire.cvpBits_length_le_cubic q.A q.t s.ambient s.rank
    (fun i j => (ha i j).size) (fun i => (ht i).size)
  refine (cache_le_wire full w).trans (Nat.add_le_add (Nat.mul_le_mul_left 2 ?_)
    ((Setup.size_self _).trans s.ambient))
  have := s.ambient
  have := s.rank
  simp only [GramActual.field, Nat.pow_eq]
  gcongr

#print axioms varianceBound
#print axioms fieldBound
#print axioms cacheBound
#print axioms variance_le
#print axioms input_le_wire
#print axioms child_iff
#print axioms field_le
#print axioms cache_eq
#print axioms cache_le_wire
#print axioms ReaderSize.field
#print axioms ReaderSize.cache

end CVPRelease.HeadRate
