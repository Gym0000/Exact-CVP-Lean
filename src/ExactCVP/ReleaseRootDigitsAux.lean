import ExactCVP.ReleaseRootDigitsBudget

/-!
# Returning a suffix table

Transport the mark estimate through the empty left block exactly as the
executable erasure does. The target variance used for filtering may be
different from the current variance used by the mark.
-/

namespace CVPRelease.RootDigits

open CVP CVP.IntegerAveraging
open Spec (Basis Coeff)

variable {m l n b W V Y U : ℕ} {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}
    {xs : Child A Q n} {zs : List (Coeff l)}

/-- Express the additive assertion before removing the empty block. -/
def Auxiliary (f : AuxReader.Factory m l) : Prop :=
  ∀ (A : Basis m l) {t : Fin m → ℚ} {Q : ℚ} {n W V Y : ℕ} {xs : Child A Q n},
    LinearIndependent ℚ A.col → (∀ u j, Spine.Fits W (A u j)) →
    (∀ u, Spine.Fits W (t u)) → 0 < Q → Spine.Fits V Q → 0 < n → Rows Y xs →
    let z := Projector.step A Q n
    let J := RecursiveWidth.depth n z.index + 1
    let reader := f A z.cut.val (Nat.le_of_lt_succ z.cut.isLt) t Q n z.index J xs
    ∀ x, ForestBound.Fits (Y + increment m l n W V J) (reader.sample x)

theorem auxiliary_raw (m l : ℕ) : Auxiliary (AuxReader.raw m l) := by
  intro A t Q n W V Y xs full ha ht pos hv hn hy z J reader
  exact mark full ha ht pos hv hn (Nat.le_of_lt_succ z.cut.isLt)
    (levels A Q hn) hy (RationalReader.blanks 0 l)

theorem auxiliary (m l : ℕ) : Auxiliary (AuxReader.erase m l) := by
  have castAux {s r : ℕ} (e : s = r) {f : AuxReader.Factory m s} (h : Auxiliary f) :
      Auxiliary (Eq.mp (congrArg (AuxReader.Factory m) e) f) := by
    subst r
    exact h
  exact castAux (Nat.zero_add l) (auxiliary_raw m l)

/-- The same additive allowance for the auxiliary reader at arbitrary rank. -/
theorem aux_mark (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs) :
    ∀ x, ForestBound.Fits (Y + budget m l n W V) ((RecursiveWidth.mark n A t Q xs).sample x) := by
  have le : increment m l n W V (RecursiveWidth.depth n (Projector.step A Q n).index + 1)
      ≤ budget m l n W V :=
    increment_mono le_rfl le_rfl le_rfl le_rfl le_rfl (depth_le A Q hn)
  intro x
  have h := auxiliary m l A full ha ht pos hv hn hy x
  exact ForestBound.fits_iff_size.mpr fun j => (h.size j).trans (Nat.add_le_add_left le _)

/-- Raw observations from an auxiliary tree batch at any repetition count.
The scoring problem D can use any represented fields at the same rank. -/
theorem aux_roots {j w R p : ℕ} (D : AuxFinish.Problem p l)
    (full : LinearIndependent ℚ A.col) (ha : ∀ u k, Spine.Fits W (A u k))
    (ht : ∀ u, Spine.Fits W (t u)) (pos : 0 < Q) (hv : Spine.Fits V Q)
    (hn : 0 < n) (hy : Rows Y xs)
    (hz : zs ∈ (AuxFinish.rawLaw j w R (RecursiveWidth.mark n A t Q xs).sample).support) :
    let B := Y + budget m l n W V
    Rows B zs ∧ D.width zs ≤ AuxFinish.commonWidth D B := by
  have h : Rows (Y + budget m l n W V) zs :=
    AuxFinish.supported_roots (fun seed => (aux_mark full ha ht pos hv hn hy seed).size) hz
  exact ⟨h, AuxFinish.width_of_roots D h⟩

/-- One tape provides both lists. The bound precedes scoring, then passes
to the actual selected sublist without any condition on its scores. -/
theorem emit_tape (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs)
    (b : ℕ) (target : ℚ) (x : Front.Bits (RecursiveWidth.request n b A t Q xs)) :
    let j := RecursiveWidth.depth n (Projector.step A Q n).index
    let w := Regime.pad n
    let R := Cover.repetitions l w b
    let sample := (RecursiveWidth.mark n A t Q xs).sample
    let raw := TableRows.raw (TableRows.standardOrder l) j w R sample x
    let out := RecursiveWidth.onTape n b A t Q target xs x
    let B := Y + budget m l n W V
    Rows B raw ∧ out.Sublist raw ∧ RecursiveWidth.TableBounds n b B out := by
  intro j w R sample raw out B
  have hs := aux_mark full ha ht pos hv hn hy
  have h := ForestBound.buildAt_bounds A t target n j w b sample hs x
  exact ⟨fun z hz i => Nat.size_le.mpr (h.2.2.1 z hz i), h.1,
    h.1.length_le.trans h.2.1, TableRows.rows_nodup .., h.2.2.2.1⟩

theorem emit (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs) {target : ℚ}
    (hz : zs ∈ (RecPlan.emit RecPlan.fair A t Q target n b xs).support) :
    RecursiveWidth.TableBounds n b (Y + budget m l n W V) zs := by
  obtain ⟨x, rfl⟩ := (RecursiveWidth.emit_support ..).mp hz
  exact (emit_tape full ha ht pos hv hn hy b target x).2.2

/-- Width interface for any raw list, including a sublist passed on to
a different score bank. -/
theorem Rows.data {p : ℕ} (h : Rows U zs) (D : AuxFinish.Problem p l) :
    D.width zs ≤ AuxFinish.commonWidth D U :=
  AuxFinish.width_of_roots D h

theorem Rows.sublist {ys : List (Coeff l)} (h : Rows U zs) (sub : ys.Sublist zs) :
    Rows U ys := fun z hz => h z (sub.subset hz)

#print axioms Auxiliary
#print axioms auxiliary_raw
#print axioms auxiliary
#print axioms aux_mark
#print axioms aux_roots
#print axioms emit_tape
#print axioms emit
#print axioms Rows.data
#print axioms Rows.sublist

end CVPRelease.RootDigits
