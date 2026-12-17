import ExactCVP.ReleaseReaderPricePrefix

/-!
# The input of the physical forest switch

Changing the column index type also changes the type of each child.
Both the support law and the signed row bound are transported through
the cut computed on the new basis.
-/

namespace CVPRelease.ReaderPrice

open SpineLaw (Rows erase reindex confidence depth)
open SpineBudget (Signed coefficients Fields)
open Spec (Basis)
open ForestArgs (Args)
open RecPlan (fair)
open FreshForest (reader)
open ScalarBounds (bits)
open InputBounds (W)

variable {p l L : ℕ} {x : Args}

/-- The deterministic input to a forest, before observing the child. -/
structure Job (p : ℕ) (x : Args) where
  basis : Basis p (15*x.d+x.tail)
  target : Fin p → ℚ
  Q : ℚ

abbrev Job.Children (j : Job p x) := ForestSwitch.Children x j.basis j.Q

/-- Use the physical column numbering for the given controller header. -/
def transport (x : Args) (e : 15*x.d+x.tail = l) (B : Basis p l) (t : Fin p → ℚ) (Q : ℚ) :
    Job p x := ⟨fun i j => B i (Fin.cast e j), t, Q⟩

/-- Equality elimination suffices even for the cut recomputed on the
physical basis. This proof also supplies the cast inside the program. -/
theorem residual {k : ℕ} (e : k = l) (B : Basis p l) (Q : ℚ) (n : ℕ) :
    k - (Projector.step (fun i j => B i (Fin.cast e j)) Q n).cut.val =
      l - (Projector.step B Q n).cut.val := by
  subst k
  rfl

def castRows (x : Args) (e : 15*x.d+x.tail = l) (B : Basis p l) (Q : ℚ)
    (C : Rows (l-(Projector.step B Q x.n).cut.val)) :=
  reindex (residual e B Q x.n) C

/-- A certificate made before dispatch, with the distribution on the
actual physical matrix and the original rank for the precision. -/
structure Priced (L : ℕ) (j : Job p x) (C : j.Children) : Prop where
  index : x.i = (Projector.step j.basis j.Q x.n).index
  fields : Fields x.n L j.basis j.target j.Q (Projector.step j.basis j.Q x.n).index
    (Forest.depth j.basis j.Q x.n + 1)
  scale : Spine.Fits (W L) j.Q
  supported : C ∈ (RecPlan.build fair x.n (confidence x.n) j.basis j.target j.Q).support
  signed : Signed (coefficients x.n L) (erase C)

/-- Reindexing preserves the input scan exactly, including when the
ambient dimension or the number of columns is zero. -/
theorem input_cast {k : ℕ} (e : k = l) (B : Basis p l) (t : Fin p → ℚ) :
    LevelBits.inputWidth (fun i j => B i (Fin.cast e j)) t = LevelBits.inputWidth B t := by
  subst k
  rfl

theorem transport_rows (x : Args) (e : 15*x.d+x.tail = l) (B : Basis p l)
    (Q : ℚ) (C : Rows (l-(Projector.step B Q x.n).cut.val)) :
    let xs := castRows x e B Q C
    erase xs = erase C ∧ xs.length = C.length ∧ ForestArgs.rowWords xs = ForestArgs.rowWords C :=
  ⟨SpineLaw.erase_reindex _ _,List.length_map _,SpineLaw.row_words _ _⟩

/-- The cast operates on the ordered output of the whole recursive draw.
No resampling is needed to obtain support on the physical coordinates. -/
theorem transport_law (x : Args) (e : 15*x.d+x.tail = l) (B : Basis p l)
    (t : Fin p → ℚ) (Q : ℚ) :
    (RecPlan.build fair x.n (confidence x.n) B t Q).map (castRows x e B Q) =
      RecPlan.build fair x.n (confidence x.n) (fun i j => B i (Fin.cast e j)) t Q :=
  (SpineLaw.build_cast fair e B t Q x.n (confidence x.n)).symm

theorem price_cast (x : Args) (e : 15*x.d+x.tail = l) {B : Basis p l}
    {t : Fin p → ℚ} {Q : ℚ} {C : Rows (l-(Projector.step B Q x.n).cut.val)}
    (idx : x.i = (Projector.step B Q x.n).index)
    (h : Fields x.n L B t Q (Projector.step B Q x.n).index
      (depth x.n (Projector.step B Q x.n).index+1))
    (scale : Spine.Fits (W L) Q)
    (mem : C ∈ (RecPlan.build fair x.n (confidence x.n) B t Q).support)
    (word : Signed (coefficients x.n L) (erase C)) :
    Priced L (transport x e B t Q) (castRows x e B Q C) := by
  refine ⟨idx.trans (SpineLaw.step_cast e B Q x.n).1.symm,?_,scale,?_,?_⟩
  · subst l
    exact h
  · have mapped : castRows x e B Q C ∈
        ((RecPlan.build fair x.n (confidence x.n) B t Q).map (castRows x e B Q)).support :=
      (PMF.mem_support_map_iff ..).mpr ⟨C,mem,rfl⟩
    rw [transport_law] at mapped
    exact mapped
  · erw [(transport_rows x e B Q C).1]
    exact word

namespace Priced

variable {j : Job p x} {C : j.Children}

theorem length (s : Priced L j C) :
    C.length ≤ ForestCost.rows x.n (confidence x.n)
      (15*x.d+x.tail-(Projector.step j.basis j.Q x.n).cut.val) :=
  RecursiveWidth.build_length s.supported

theorem counter (s : Priced L j C) :
    bits C.length ≤ 8*x.n + confidence x.n + 5 :=
  RecursiveWidth.length_bits ((Nat.sub_le ..).trans s.fields.cols) s.length

theorem input (s : Priced L j C) : LevelBits.inputWidth j.basis j.target ≤ W L :=
  LevelBits.inputWidth_le_iff.mpr ⟨s.fields.matrix,s.fields.target⟩

/-- On every branch that constructs a fresh request, the same physical
reader satisfies all the scalar estimates. -/
theorem estimate (s : Priced L j C) (ne : 0 < C.length) :
    Estimate x.n L (reader x j.basis j.target j.Q C ne) :=
  raw_signed rfl s.fields s.scale (InputBounds.index_le ..) rfl
    ((List.length_map _).trans_le s.length) le_rfl s.signed

theorem both (s : Priced L j C) (ne : 0 < C.length) :
    let q := reader x j.basis j.target j.Q C ne
    HeadRate.readerSize q ≤ price x.n L ∧ q.reader.count ≤ price x.n L :=
  (s.estimate ne).both

theorem total (s : Priced L j C) (ne : 0 < C.length) :
    let q := reader x j.basis j.target j.Q C ne
    HeadRate.readerSize q + q.reader.count ≤ price x.n L :=
  (s.estimate ne).total

end Priced

/-- The other branch does not run a fresh head. The exact prepared
sampler has count zero, even at a positive cut. -/
theorem vacant (j : Job p x) (C : j.Children) (empty : C = []) :
    let step := Projector.step j.basis j.Q x.n
    ForestSwitch.step x j.basis j.target j.Q C =
      VacantForest.reserve (ForestLoop.Batch.fromArgs x) ∧
    (SeriesRows.prepare j.basis (Nat.le_of_lt_succ step.cut.isLt) j.target j.Q x.n step.index
      (Forest.depth j.basis j.Q x.n+1) C).count = 0 := by
  subst C
  exact ⟨rfl,rfl⟩

#print axioms Job
#print axioms Job.Children
#print axioms transport
#print axioms residual
#print axioms castRows
#print axioms input_cast
#print axioms transport_rows
#print axioms transport_law
#print axioms price_cast
#print axioms Priced.length
#print axioms Priced.counter
#print axioms Priced.input
#print axioms Priced.estimate
#print axioms Priced.both
#print axioms Priced.total
#print axioms vacant

end CVPRelease.ReaderPrice
