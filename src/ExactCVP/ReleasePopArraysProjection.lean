import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseAuxScalar
import ExactCVP.ReleaseRisePrice
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseReaderPrice
import ExactCVP.ReleaseCachePrice
import ExactCVP.ReleaseRootDigits
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseLinkRate

/-! # Integer data at the actual reverse traversal offset

The original wire of the current call is cleared once. The suffix uses the
determinant multiplier of that run, including when it has no columns.
-/
namespace CVPRelease.PopArrays

open LinftySVP.Algorithm (Program State)
open GramScale (columns rhs)
open ListSpine (desc variance Descent)
open RootReturn (Data)
open SpineLaw (Table)
open RiseLoop (Request base)

variable {m n L H g a i unit : ℕ} {D : Data m n} {P : Program} {s v u : State}
    {xs : Table} {hi : i+1 < (desc D H g a).frames.length}

/-- The original public certificate, with the caller's own variance and margin. -/
abbrev Original (D : Data m n) (L : ℕ) :=
  SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L
    (SpineBudget.backwards D.A (variance D))

/-- The job passed to the installed auxiliary program. -/
noncomputable abbrev popped (D : Data m n) (H g a i : ℕ)
    (hi : i+1 < (desc D H g a).frames.length) (xs : Table) (u : State) :=
  AuxRequest.job (desc D H g a) (columns D.A D.t) (rhs D.A D.t) i hi xs u

/-- Changing the suffix rank to the forest index type only casts column indices. -/
theorem project_cast {A : Spec.Basis m n} {t : Fin m → ℚ}
    {X : GramCore.Data m n} {y : GramCore.Column m} {d : ℤ} {w k r : ℕ}
    (h : LayerPrice.Layer A t X y d w) (hk : k ≤ n) (e : n-k = r) :
    LayerPrice.Layer (CacheLeaf.suffixBasis A e) (RationalChart.projectOff A k t)
      (CacheLeaf.suffixData X y e) (GramCore.run X y k).target
      (GramRebase.scale X y d k) (LayerPrice.expanded w) := by
  subst r
  exact h.project hk

/-- The source is the canonical encoding of this call, also for a shifted target. -/
theorem canonical (cert : Original D L) :
    LayerPrice.Canonical D.A D.t (InputBounds.W L) :=
  LayerPrice.original cert.input.independent _ cert.input.target.length

/-- The offset is the start stored at port 170 for the later frame. The cache
uses the original scale multiplied by the pivot at that offset. -/
theorem inherited (down : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u) (high : 265 ≤ base u.mem) :
    let j := popped D H g a i hi xs u
    let X := columns D.A D.t
    let y := rhs D.A D.t
    let d := Twice.inputDen D.A D.t
    j.cur = (desc D H g a).frames[i+1] ∧
    u.mem 170 = (j.cur.start : ℤ) ∧
    j.cols = (fun c => LayerPrice.suffix X y j.cur.start (Fin.cast j.rank_eq.symm c)) ∧
    j.rhs = (GramCore.run X y j.cur.start).target ∧
    j.den = GramRebase.scale X y d j.cur.start ∧
    j.current = CacheLeaf.suffixCache X y d j.rank_eq :=
  ⟨rfl,(AuxRequest.facts down.original req high).2.offset,rfl,rfl,rfl,rfl⟩

/-- Data and full cache bounds after one projection of the whole input.
No induction on the number of earlier projections is involved. -/
theorem projected (cert : Original D L) (down : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u) (high : 265 ≤ base u.mem) :
    let j := popped D H g a i hi xs u
    let w := LayerPrice.expanded (InputBounds.W L)
    LayerPrice.Layer j.basis j.point j.cols j.rhs j.den w ∧
    ChartPack.Small j.current (LayerPrice.expanded w) := by
  intro j w
  have ok : AuxEntry.Valid j := (AuxRequest.facts down.original req high).1
  have layer : LayerPrice.Layer j.basis j.point j.cols j.rhs j.den w :=
    project_cast (canonical cert) ok.ctx.bounded j.rank_eq
  exact ⟨layer,layer.small⟩

#print axioms Original
#print axioms popped
#print axioms project_cast
#print axioms canonical
#print axioms inherited
#print axioms projected

end CVPRelease.PopArrays
