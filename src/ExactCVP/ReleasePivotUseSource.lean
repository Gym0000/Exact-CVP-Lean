import ExactCVP.ReleasePivotUseApply

/-!
# From original suffix coefficients and cleared data to the scaled update
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open Pivot (active input pivot readPivot)
variable {W : Window} {p q d m n w : ℕ} {s u : Mem}
    {i : Fin n} {z : Fin (n-i.val) → ℤ} {l : Layout W (active z)}
    {X : Matrix (Fin m) (Fin n) ℤ} {B : Spec.Basis m n} {D : ℚ}

open Pivot.Scan (Loaded)
open CVPBase.Distance (denominator)
variable {src : ℕ} {t : Fin m → ℚ}

structure SourceLayout {a : ℕ} (l : Layout W a) (q p d m n : ℕ) : Prop extends
    ApplyLayout l q p d m n where
  vector : apart q (m*n) l.vec a
  matrix : apart q (m*n) l.mat (a*a)

def fromSourceText : Text := .seq Pivot.Scan.program applyText

def totalWidth (n w : ℕ) (z : Fin m → ℤ) :=
  requiredWidth m (magnitude z) + w + n.size

theorem covers (z : Fin m → ℤ) :
    requiredWidth m (magnitude z) ≤ totalWidth n w z ∧
    productWidth n w (pivotWidth z) ≤ totalWidth n w z := by
  have := scan_width z
  unfold productWidth totalWidth
  omega

theorem Args.after_scan (h : Args q p d m i s)
    (fr : SameOutside (Pivot.Scan.footprint l.vec l.mat (active z)) s u) : Args q p d m i u :=
  ⟨h.header.after_scan (l := l) fr,
   (scan_keep (l := l) fr 203 (by decide) (by decide)).trans h.rows,
   (scan_keep (l := l) fr 204 (by decide) (by decide)).trans h.left,
   (scan_keep (l := l) fr 205 (by decide) (by decide)).trans h.dst⟩

theorem SourceLayout.keep (lay : SourceLayout l q p d m n)
    (fr : SameOutside (Pivot.Scan.footprint l.vec l.mat (active z)) s u) (left : TableAt s q X) :
    TableAt u q X := by
  have high := lay.mul.leftHigh
  have vec := lay.vector
  have mat := lay.matrix
  unfold apart at vec mat
  intro r j
  have := Edge.flat_bound r j
  refine (fr _ ?_).trans (left r j)
  simp [Pivot.Scan.footprint,Pivot.Scan.area,
    LinftySVP.Layered.Main.Impl.ReduceBasis.Completion.writes,show ctl = 256 from rfl]
  omega

theorem from_source (lay : SourceLayout l q p d m n) (h : Args q p d m i s)
    (load : Loaded l src s) (hz : z ≠ 0) (left : TableAt s q X)
    (hx : FitsTable w X) (scaled : Scaled D B X)
    (wide : totalWidth n w z ≤ (W.env 0).width) :
    Runs W fromSourceText s (scanTicks z + applyTicks m n)
      (Pivot.Scan.footprint l.vec l.mat (active z) ∪ applyWrites p d m n)
      (Updated q p d w D B X i z) := by
  obtain ⟨hs,hm⟩ := covers (n := n) (w := w) z
  apply (scan_run load (hs.trans wide)).seq
  intro v fr post
  exact update_run lay.toApplyLayout (h.after_scan (l := l) fr) post.1 post.2 hz
    (lay.keep fr left) hx scaled (hm.trans wide)

/-- The actual table from denominator clearing, indexed by row then column. -/
def cleared (B : Spec.Basis m n) (t : Fin m → ℚ) : Matrix (Fin m) (Fin n) ℤ :=
  fun r j => GramScale.columns B t j r

theorem cleared_eq (B : Spec.Basis m n) (t : Fin m → ℚ) (r : Fin m) (j : Fin n) :
    cleared B t r j = ScoreRAM.clearedX B t r j := by
  simp only [cleared,GramScale.columns,ScoreRAM.clearedX,Twice.inputDen_eq]

theorem cleared_scaled (B : Spec.Basis m n) (t : Fin m → ℚ) :
    Scaled (denominator B t) B (cleared B t) := by
  intro r j
  rw [cleared_eq]
  exact CVPBase.Distance.clear_eq _ (CVPBase.Distance.entry_dvd B t r j)

theorem prepared_run (lay : SourceLayout l q p d m n) (h : Args q p d m i s)
    (load : Loaded l src s) (hz : z ≠ 0) (data : DenomRAM.Prepared B t q s)
    (wide : totalWidth n (Spec.cvpBits B t).length z ≤ (W.env 0).width) :
    Runs W fromSourceText s (scanTicks z + applyTicks m n)
      (Pivot.Scan.footprint l.vec l.mat (active z) ∪ applyWrites p d m n)
      (Updated q p d (Spec.cvpBits B t).length (denominator B t) B (cleared B t) i z) :=
  from_source lay h load hz (data.matrix t 0)
    (fun r j => (GramActual.cleared data).1 j r) (cleared_scaled B t) wide

theorem fromSource_coinFree : RSA.Machine.Primitives.coinFree (lowered fromSourceText) = true :=
  coinFree_seq Pivot.program_coinFree apply_coinFree

#print axioms fromSourceText
#print axioms cleared
#print axioms from_source
#print axioms prepared_run
end CVPRelease.PivotUse
