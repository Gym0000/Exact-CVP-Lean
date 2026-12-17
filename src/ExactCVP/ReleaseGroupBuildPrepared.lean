import ExactCVP.ReleaseGroupBuildLookup

/-! # Canonical denominator clearing and the three physical projections -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

open Spec (Basis Coeff)
open Twice (prepare Placement)
open CVPBase.Distance (denominator)
open ScoreRAM (wireWidth)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {l : Plan} {B : Basis m n} {t t₁ t₂ : Fin m → ℚ} {P : Program} {start : State}

/-- A single coefficient bound suffices for both lists and the shift.
The matrix and target widths follow from the original CVP encoding. -/
theorem prepared_bounds (B : Basis m n) (place : Placement t t₁ t₂)
    (ha : FitsTable w A) (hy : FitsTable w Y) (hh : Fits w h) :
    Bounds (wireWidth B t w) (prepare B t t₁ t₂) A Y h := by
  have data := OtherRows.prepared_bounds B place hh hy
  have size := Twice.prepare_size B place
  exact ⟨⟨fun i j => (ha i j).trans (le_max_right ..), data.shift, data.matrix,
    fun j => (size.first j).trans (le_max_left ..)⟩, data.rows, data.second⟩

/-- The two occurrences used for a midpoint and a difference may be
different. At every pair of ranks in a single descriptor they have the
same label, so their joint integer score is exactly four times the
original key of the recovered coefficient. -/
theorem Descriptor.score {key : Coeff n} {j a : ℕ} {ids : List (Fin r)}
    (sl : Descriptor l A p j a ids key z) (place : Placement t t₁ t₂)
    (d : Built l (prepare B t t₁ t₂) A Y h p z) (i k : Fin ids.length) (o : Fin v) :
    let f := ids.get i
    let g := ids.get k
    let c := Twice.recover h (A (p f).1) (A (p f).2) (A (p g).1) (A (p g).2) (Y o)
    (∑ e : Fin m, (z (l.left.mid+f.val*m+e.val) + z (l.left.delta+g.val*m+e.val) +
      z (l.right.out+o.val*m+e.val))^2) = 4 * CVPBase.Distance.key B t c := by
  have eq := (sl.at_rank d i).2.2.2.1.trans (sl.at_rank d k).2.2.2.1.symm
  refine Eq.trans ?_ (Twice.score_key B h place eq (Y o))
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [(sl.at_rank d i).2.2.2.2 e |>.1, (sl.at_rank d k).2.2.2.2 e |>.2,
    d.other.out o e]
  rfl

/-- Physical words at scale twice the canonical denominator, for either
placement of the original target. -/
theorem Built.scaled (d : Built l (prepare B t t₁ t₂) A Y h p z) (place : Placement t t₁ t₂) :
    (∀ (i : Fin r) (e : Fin m),
      (z (l.left.mid+i.val*m+e.val) : ℝ) =
        (2 * (denominator B t : ℝ)) * Twice.W B t₁ h (A (p i).1) (A (p i).2) e ∧
      (z (l.left.delta+i.val*m+e.val) : ℝ) =
        (2 * (denominator B t : ℝ)) * Twice.Z B t₁ h (A (p i).1) (A (p i).2) e) ∧
    (∀ (i : Fin v) (e : Fin m), (z (l.right.out+i.val*m+e.val) : ℝ) =
        (2 * (denominator B t : ℝ)) * Twice.V B t₂ h (Y i) e) := by
  constructor
  · intro i e
    rw [d.material.mid i e, d.material.delta i e]
    exact ⟨Twice.W'_real B h place _ _ e, Twice.Z'_real B h (t₂ := t₂) _ _ e⟩
  · intro i e
    rw [d.other.out i e]
    exact Twice.V'_real B h place _ e

theorem prepared_placed (place : Placement t t₁ t₂) (b : Space x u r v m n)
    (e : Entry x (prepare B t t₁ t₂) A Y h p start.mem)
    (ha : FitsTable w A) (hy : FitsTable w Y) (hh : Fits w h)
    (live : start.halted = false) (code : At P start.pc (program start.pc)) :
    ∃ z k, Execution P start z k (wireWidth B t w) x (prepare B t t₁ t₂) A Y h p :=
  build_placed b e (prepared_bounds B place ha hy hh) live code

#print axioms prepared_bounds
#print axioms Descriptor.score
#print axioms Built.scaled
#print axioms prepared_placed

end CVPRelease.GroupBuild
