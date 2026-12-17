import ExactCVP.ReleaseEmitCastReader

/-!
# One projected tree

The order equality is coordinatewise. It applies to the actual zip and
peel, before any assumptions on the lengths or laws of the two arrays.
The uniform matrix law collapses to the same matrix used by the reader.
-/

namespace CVPRelease.EmitCast

open CVP CVP.BinaryFiber CVP.IntegerAveraging
open GDD.Prob (iidList)
open Front (Bits groups arrivals cap)
open SpineLaw (Rows reindex depth)

variable {p l k L : ℕ}

theorem order (i : Fin (15*0+l)) :
    Shear.order 0 l i = Sum.inr (Fin.cast (rank l) i) := by
  rw [← Shear.splitIndex_eq, Shear.splitIndex, dite_eq_right (Nat.not_lt_zero _)]
  rfl

theorem peel_cast (e : k = l) (o : Fin k ≃ Fin (15*0) ⊕ Fin l)
    (ho : ∀ i, o i = Sum.inr (Fin.cast e i)) (M : Maps (15*0) l)
    (j quota : ℕ) (xs : Rows k) (rs : List ℕ) :
    reindex e.symm (Peel.go M o (groups j) quota j (rs.zip xs)) =
      Peel.go M (TableRows.standardOrder l) (groups j) quota j (rs.zip (reindex e.symm xs)) := by
  subst k
  have eq : o = TableRows.standardOrder l := Equiv.ext ho
  rw [eq, SpineLaw.reindex_self]
  rfl

theorem collect (M : Maps (15*0) l) (j w : ℕ) (xs : Rows (15*0+l)) (rs : List ℕ) :
    lowerRows (SplitPaths.collect M j (cap l 0 w) xs rs) =
      ProjectForest.collect j w (lowerRows xs) rs := by
  rw [TableRows.maps_unique M (ProjectForest.empty l)]
  exact peel_cast (rank l) (Shear.order 0 l) order _ _ _ _ _

/-- The uniform draw, including its type, is the matrix producer's law. -/
theorem matrix (M : Maps (15*0) l) : MatrixDraw.law 0 l = PMF.pure M := by
  have e : (id : Maps (15*0) l → _) = Function.const _ M :=
    funext fun N => TableRows.maps_unique N M
  rw [← PMF.map_id (MatrixDraw.law 0 l), e, PMF.map_const]

/-- The zero-row case still makes two independent batches. The path
array includes the root digits even when the mark has width zero. -/
theorem fresh (j w : ℕ) (s : Front.Sampler 0 l (15*0+l) L) (M : Maps (15*0) l) :
    let u := arrivals l 0 w
    SplitPaths.tree j l w s =
      (iidList ((Poisson.uniform (Bits L)).map (s M)) u).bind fun xs =>
        (SplitPaths.routeWords j u).map (SplitPaths.collect M j (cap l 0 w) xs) := by
  have h : Poisson.uniform (Maps (15*0) l) = PMF.pure M := matrix M
  rw [SplitPaths.tree, h, PMF.pure_bind, congrArg (fun m => arrivals m 0 w) (rank l)]

/-- Push both batches through the same deterministic peel. -/
theorem tree_cast (j w : ℕ) (s : Front.Sampler 0 l (15*0+l) L) (M : Maps (15*0) l) :
    (SplitPaths.tree j l w s).map lowerRows = ProjectForest.one j w (lower ∘ s M) := by
  rw [fresh j w s M, PMF.map_bind, ProjectForest.one, ← PMF.map_comp,
    SplitPaths.iid_map _ lower, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext xs
  rw [PMF.map_comp]
  apply congrArg (fun f => PMF.map f (SplitPaths.routeWords _ _))
  funext rs
  exact collect M j w xs rs

variable (B : Spec.Basis p l) (y : Fin p → ℚ) (v : ℚ) (n : ℕ)
    (child : Rows (l-(Projector.step B v n).cut.val))

theorem mark_law (M : Maps (15*0) l) :
    let r := prepared B y v n child
    let a := mark B y v n child
    ((Poisson.uniform (Bits r.count)).map (r.read M)).map lower =
      (Poisson.uniform (Bits a.bits)).map a.sample := by
  dsimp only
  rw [erase_eq B y v n child M, PMF.map_comp]
  rfl

/-- One complete conditional batch in the projected coordinates. -/
theorem batch_cast (M : Maps (15*0) l) (u : ℕ) :
    let r := prepared B y v n child
    let a := mark B y v n child
    (iidList ((Poisson.uniform (Bits r.count)).map (r.read M)) u).map lowerRows =
      iidList ((Poisson.uniform (Bits a.bits)).map a.sample) u := by
  dsimp only
  rw [← mark_law B y v n child M, SplitPaths.iid_map _ lower]
  rfl

/-- One tree with the actual dependent mark of the recursive emitter. -/
theorem one (j w : ℕ) :
    (SplitPaths.tree j l w (prepared B y v n child).read).map lowerRows =
      ProjectForest.one j w (mark B y v n child).sample := by
  rw [tree_cast j w _ (ProjectForest.empty l), erase_eq B y v n child (ProjectForest.empty l)]
  rfl

/-- Joint transport preserves tree boundaries, including empty trees. -/
theorem history (j w R : ℕ) :
    (iidList (SplitPaths.tree j l w (prepared B y v n child).read) R).map
        (List.map lowerRows) =
      iidList (ProjectForest.one j w (mark B y v n child).sample) R := by
  rw [← one, SplitPaths.iid_map]

#print axioms order
#print axioms peel_cast
#print axioms collect
#print axioms matrix
#print axioms fresh
#print axioms tree_cast
#print axioms mark_law
#print axioms batch_cast
#print axioms one
#print axioms history

end CVPRelease.EmitCast
