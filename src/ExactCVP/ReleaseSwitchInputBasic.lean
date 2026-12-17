import ExactCVP.ReleaseAuxScalar
import ExactCVP.ReleaseListRoot
import ExactCVP.ReleaseOriginalCast
import ExactCVP.ReleaseReaderPrice
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseVacantRate
import ExactCVP.ReleaseTreeTailRate
import ExactCVP.ReleaseLinkRate

/-!
# Numerical inputs to the forest switch

The layer prefix changes the free pointer. Its original dimensions and
index still determine the depth at the switch. Counts, addresses and
code positions enter in binary, whereas both depths enter in value.
-/

namespace CVPRelease.SwitchInput

open CVP.Parameters (Cost HasRate)
open ForestArgs (Args)
open LayerTables (reposition)
open SpineLaw (Rows reindex)

variable {m : ℕ}

/-- One width for both arms of the switch, before inspecting the child count. -/
structure Inputs (x : Args) (A : Spec.Basis m (15*x.d+x.tail)) (t : Fin m → ℚ)
    (Q : ℚ) (xs : ForestSwitch.Children x A Q) (p : FreshForest.Ports)
    (len pc b : ℕ) : Prop extends VacantRate.Sizes x len pc b where
  ambient : m ≤ b
  inner : x.j ≤ b
  projection : (Projector.step A Q x.n).index ≤ b
  depth : Forest.depth A Q x.n ≤ b
  ports : TreeTailRate.PortBits p b
  children : xs.length.size ≤ b
  signed : ∀ v ∈ xs, ∀ i, ScalarBounds.signedBits (v i) ≤ b
  wire : LevelBits.inputWidth A t ≤ b
  rational : ScalarBounds.ratBits Q ≤ b

/-- The chart cursor covers the original allocation and also dominates
the linear address budget for the copied auxiliary rows. -/
def width (b : ℕ) := LayerPrice.cursor b + LayerPrice.depth b + 13

theorem width_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => width (B n L)) 0 :=
  ((LayerPrice.cursor_rate h).add (LayerPrice.depth_rate h)).add (LinkRate.const_rate 13)

theorem cursor_le (b : ℕ) : LayerPrice.cursor b ≤ width b :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem depth_le (b : ℕ) : LayerPrice.depth b ≤ width b :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem linear_le (b : ℕ) : 4*b+13 ≤ width b := by
  unfold width LayerPrice.cursor LayerPrice.S LayerPrice.fixed
  omega

theorem offset_le (b : ℕ) : b+13 ≤ width b := (show b+13 ≤ 4*b+13 by omega).trans (linear_le b)

theorem le_width (b : ℕ) : b ≤ width b := (Nat.le_add_right ..).trans (offset_le b)

variable {b w len pc k l f : ℕ} {x : Args} {A : Spec.Basis m (15*x.d+x.tail)}
    {t : Fin m → ℚ} {Q : ℚ} {xs : ForestSwitch.Children x A Q} {p : FreshForest.Ports}

/-- Preserve the same physical arguments when using a larger common budget. -/
theorem Inputs.mono (h : Inputs x A t Q xs p len pc b) (le : b ≤ w) :
    Inputs x A t Q xs p len pc w :=
  ⟨⟨⟨h.rank.trans le, h.current.trans le, h.split.trans le, h.exponent.trans le,
      h.index.trans le, h.confidence.trans le, h.pointer.trans le⟩,
    h.host.trans le, h.start.trans le⟩,
    h.ambient.trans le, h.inner.trans le, h.projection.trans le, h.depth.trans le,
    ⟨h.ports.sums.trans le, h.ports.table.trans le, h.ports.rows.trans le, h.ports.qs.trans le⟩,
    h.children.trans le, fun v hv i => (h.signed v hv i).trans le, h.wire.trans le,
    h.rational.trans le⟩

/-- The RAM bound counts magnitude bits. A signed coefficient needs one
more bit even when it is zero. -/
theorem signed_of_table {ys : Rows l} (h : Edge.FitsTable b ys.get) :
    ∀ v ∈ ys, ∀ i, ScalarBounds.signedBits (v i) ≤ b+1 := by
  intro v hv i
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hv
  rw [ScalarBounds.signedBits_eq]
  exact Nat.add_le_add_right (h r i) 1

/-- Reindexing changes neither the child count nor the coefficient widths.
This also applies when the number of coordinates or rows is zero. -/
theorem reindex_bounds (e : k = l) {ys : Rows l}
    (count : ys.length.size ≤ b) (table : Edge.FitsTable b ys.get) :
    (reindex e ys).length.size ≤ b ∧
    ∀ v ∈ reindex e ys, ∀ i, ScalarBounds.signedBits (v i) ≤ b+1 := by
  subst k
  rw [SpineLaw.reindex_self]
  exact ⟨count, signed_of_table table⟩

theorem depth_eq (idx : x.i = (Projector.step A Q x.n).index) :
    x.j = Forest.depth A Q x.n := by
  rw [Args.j, Args.levels, Args.ell, idx]
  rfl

/-- Reuse the shape at the prefix entry. Only the cursor, the ports and
the code location have to be taken at the later switch site. -/
theorem of_layer (shape : LayerPrice.Shape x m k b)
    (idx : x.i = (Projector.step A Q x.n).index)
    (ptr : f.size ≤ width b) (ports : TreeTailRate.PortBits p (width b))
    (host : len.size ≤ b) (site : pc.size ≤ b+13)
    (count : xs.length.size ≤ b)
    (signed : ∀ v ∈ xs, ∀ i, ScalarBounds.signedBits (v i) ≤ b+1)
    (wire : LevelBits.inputWidth A t ≤ b) (rat : ScalarBounds.ratBits Q ≤ b) :
    Inputs (reposition x f) A t Q xs p len pc (width b) := by
  have le := le_width b
  have inner : x.j ≤ width b := (Nat.sub_le x.levels 1).trans (shape.levels_le.trans (depth_le b))
  have sign : b+1 ≤ width b := (show b+1 ≤ b+13 by omega).trans (offset_le b)
  exact ⟨⟨⟨shape.original.trans le, shape.rank.trans le, shape.split.trans le,
      shape.exponent.trans le, shape.index.trans le, shape.confidence.trans le, ptr⟩,
    host.trans le, site.trans (offset_le b)⟩,
    shape.ambient.trans le, inner, idx.symm.le.trans (shape.index.trans le),
    (depth_eq idx).symm.le.trans inner, ports, count.trans le,
    fun v hv i => (signed v hv i).trans sign, wire.trans le, rat.trans le⟩

#print axioms width
#print axioms width_rate
#print axioms Inputs.mono
#print axioms signed_of_table
#print axioms reindex_bounds
#print axioms of_layer

end CVPRelease.SwitchInput
