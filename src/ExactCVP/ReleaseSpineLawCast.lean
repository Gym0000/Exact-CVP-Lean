import ExactCVP.ReleaseSpineLawOutput

/-!
# Transport to the exact recursive types

The matrix requested by the local recursion can have a syntactically
different number of columns from the matrix addressed by the records.
The lemmas here move the inputs, the typed return values, and the actual
row words across that equality.
-/

namespace CVPRelease.SpineLaw

open CVP.IntegerAveraging (Vec)
open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame Follows Context)

variable {p n k l : ℕ} {f g : Frame n}

theorem reindex_self : reindex (rfl : l = l) = id := by
  funext rows
  exact List.map_id rows

theorem reindex_trans {m : ℕ} (h : k = l) (e : l = m) (rows : Rows m) :
    reindex h (reindex e rows) = reindex (h.trans e) rows := by
  subst k l
  rw [reindex_self]
  rfl

theorem row_words (e : k = l) (rows : Rows l) :
    ForestArgs.rowWords (reindex e rows) = ForestArgs.rowWords rows := by
  rw [← flatten_erase, ← flatten_erase, erase_reindex]

theorem step_cast (e : k = l) (B : Spec.Basis p l) (v : ℚ) (n : ℕ) :
    let z := Projector.step (B.submatrix id (Fin.cast e)) v n
    let w := Projector.step B v n
    z.index = w.index ∧ z.cut.val = w.cut.val ∧ z.variance = w.variance := by
  subst k
  exact ⟨rfl, rfl, rfl⟩

/-- The transport needed by the *input* rows of an emission. -/
theorem residual_cast (e : k = l) (B : Spec.Basis p l) (v : ℚ) (n : ℕ) :
    k - (Projector.step (B.submatrix id (Fin.cast e)) v n).cut.val =
      l - (Projector.step B v n).cut.val :=
  congrArg₂ Nat.sub e (step_cast e B v n).2.1

theorem score_cast (e : k = l) (B : Spec.Basis p l) (y : Fin p → ℚ) (v : Vec l) :
    TableRows.score (B.submatrix id (Fin.cast e)) y (v ∘ Fin.cast e) =
      TableRows.score B y v := by
  subst k
  rfl

theorem next_score (A : Spec.Basis p n) (t : Fin p → ℚ) (edge : Follows f g) (v : Vec g.cols) :
    TableRows.score (Projector.image (Projector.image A f.start) f.cut)
      (projectOff (Projector.image A f.start) f.cut (projectOff A f.start t))
      (v ∘ Fin.cast (f.remaining_eq.symm.trans edge.cols.symm)) =
    TableRows.score (Projector.image A g.start) (projectOff A g.start t) v := by
  rw [next_basis A edge, next_target A t edge]
  exact score_cast _ _ _ _

variable {M : Type → Type} [Monad M] [LawfulMonad M] (bits : RecPlan.SupplyBits M)

/-- Transport commutes with the actual typed continuation, before any
averaging over the child or erasure of the output. -/
theorem emit_cast (e : k = l) (B : Spec.Basis p l) (y : Fin p → ℚ)
    (v target : ℚ) (n b : ℕ) (xs : Rows (l - (Projector.step B v n).cut.val)) :
    RecPlan.emit bits (B.submatrix id (Fin.cast e)) y v target n b
        (reindex (residual_cast e B v n) xs) =
      reindex e <$> RecPlan.emit bits B y v target n b xs := by
  subst k
  have eq := congrFun (reindex_self (l := l - (Projector.step B v n).cut.val)) xs
  change RecPlan.emit bits B y v target n b (reindex rfl xs) = _
  rw [eq, reindex_self, id_map]
  rfl

theorem build_cast (e : k = l) (B : Spec.Basis p l) (y : Fin p → ℚ)
    (v : ℚ) (n b : ℕ) :
    RecPlan.build bits n b (B.submatrix id (Fin.cast e)) y v =
      reindex (residual_cast e B v n) <$> RecPlan.build bits n b B y v := by
  subst k
  change RecPlan.build bits n b B y v = reindex rfl <$> RecPlan.build bits n b B y v
  rw [reindex_self, id_map]

/-- Decode once at the rank requested by the recursive caller. -/
theorem emit_read_cast (e : k = l) (B : Spec.Basis p l) (y : Fin p → ℚ)
    (v target : ℚ) (n b : ℕ) (child : Table) :
    let C := B.submatrix id (Fin.cast e)
    RecPlan.emit bits C y v target n b (read (k - (Projector.step C v n).cut.val) child) =
      reindex e <$> RecPlan.emit bits B y v target n b
        (read (l - (Projector.step B v n).cut.val) child) := by
  intro C
  rw [read_reindex (residual_cast e B v n)]
  exact emit_cast bits e B y v target n b _

/-- The continuation in the local coordinates of the caller is exactly
the one computed from the two original offsets, with the displayed
transport on the output rows. -/
theorem local_emit {A : Spec.Basis p n} (ctx : Context (gsLengthSq A) n g)
    (edge : Follows f g) (t : Fin p → ℚ) (b : ℕ) (child : Table) :
    let C := Projector.image (Projector.image A f.start) f.cut
    let y := projectOff (Projector.image A f.start) f.cut (projectOff A f.start t)
    RecPlan.emit bits C y g.variance (goalSq f) n b
        (read (f.cols - f.cut - (Projector.step C g.variance n).cut.val) child) =
      reindex (f.remaining_eq.symm.trans edge.cols.symm) <$> recorded bits A t b f g child := by
  dsimp only
  rw [next_basis A edge, next_target A t edge, recorded_eq bits ctx]
  exact emit_read_cast bits _ _ _ _ _ _ _ _

#print axioms reindex_self
#print axioms reindex_trans
#print axioms row_words
#print axioms step_cast
#print axioms residual_cast
#print axioms score_cast
#print axioms next_score
#print axioms emit_cast
#print axioms build_cast
#print axioms emit_read_cast
#print axioms local_emit

end CVPRelease.SpineLaw
