import ExactCVP.ReleaseEmitCastTree

/-!
# Fresh physical leaves and the empty map

`LeafBatch.joint` is defined by a monadic traversal of a replicated
list. Its law is exactly the mark batch of `SplitPaths.tree`. The
additional path words are independent of the leaf tapes.
-/

namespace CVPRelease.EmitCast

open CVP CVP.BinaryFiber CVP.IntegerAveraging
open Front (Bits arrivals cap)
open SpineLaw (Rows depth)
open GDD.Prob (iidList iidList_zero iidList_succ)

variable {p l c : ℕ}

theorem replicate_law {α : Type} (μ : PMF α) (u : ℕ) :
    (List.replicate u ()).mapM (fun _ => μ) = iidList μ u := by
  induction u with
  | zero => rw [iidList_zero]; rfl
  | succ u ih =>
    rw [List.replicate_succ, List.mapM_cons, ih, iidList_succ]
    rfl

/-- A fixed nonempty request already contains the unique key. No
independent copy of the matrix is needed to explain a fresh batch. -/
theorem joint (q : EndLeaf.Request 0 l p c) (u : ℕ) :
    LeafBatch.joint q u =
      iidList ((Poisson.uniform (Bits q.reader.count)).map
        (q.reader.read (ProjectForest.empty l))) u := by
  rw [LeafBatch.joint, replicate_law, TableRows.maps_unique q.M (ProjectForest.empty l)]
  rfl

theorem keyed (q : EndLeaf.Request 0 l p c) (M : Maps (15*0) l) :
    TreeHead.keyed q M = q := by
  rw [TableRows.maps_unique M q.M]
  rfl

/-- The matrix field used by the real tree head is also the one used
for the final peel. -/
theorem joint_tree (q : EndLeaf.Request 0 l p c) (j w : ℕ) :
    let u := arrivals l 0 w
    SplitPaths.tree j l w q.reader.read =
      (LeafBatch.joint q u).bind fun xs =>
        (SplitPaths.routeWords j u).map (SplitPaths.collect q.M j (cap l 0 w) xs) := by
  intro u
  rw [fresh j w _ q.M, joint, TableRows.maps_unique q.M (ProjectForest.empty l)]

variable (B : Spec.Basis p l) (y : Fin p → ℚ) (v : ℚ) (n : ℕ)
    (child : Rows (l-(Projector.step B v n).cut.val))

/-- A formulation with the literal fresh-tape law and traversal, also
defined on an empty child. Here the sole map is supplied internally. -/
theorem fresh_batch (j w : ℕ) :
    let r := prepared B y v n child
    let M := TreeHead.zeroMap 0 l
    let u := arrivals l 0 w
    SplitPaths.tree j l w r.read =
      ((List.replicate u ()).mapM (fun _ =>
        (TapeRAM.tapeLaw r.count).map (r.read M))).bind fun xs =>
          (SplitPaths.routeWords j u).map (SplitPaths.collect M j (cap l 0 w) xs) := by
  intro r M u
  rw [replicate_law]
  exact fresh j w r.read M

/-- Instantiate the existing nonempty ABI on the physical child. -/
def request (pos : 0 < child.length) :
    EndLeaf.Request 0 l p (Projector.step (widen B) v n).cut.val :=
  let z := Projector.step (widen B) v n
  TreeHead.reader (widen B) (Nat.le_of_lt_succ z.cut.isLt) y v n z.index (depth n z.index)
    (childRows B v n child) (by
      cases child with
      | nil => exact pos
      | cons _ _ => exact Nat.zero_lt_succ _)

variable (pos : 0 < child.length)

theorem request_reader :
    (request B y v n child pos).reader = prepared B y v n child := rfl

theorem request_fields :
    let q := request B y v n child pos
    let z := Projector.step B v n
    q.xs.length = child.length ∧ ForestArgs.rowWords q.xs = ForestArgs.rowWords child ∧
      q.i = z.index ∧ q.J = depth n z.index + 1 ∧ q.M = RationalReader.blanks 0 l ∧
      q.reader.count = (mark B y v n child).bits :=
  ⟨child_count B v n child, child_words B v n child, (window B v n).1,
    congrArg (fun i => depth n i + 1) (window B v n).1, TableRows.maps_unique _ _,
    (count B y v n child).symm⟩

theorem request_law (u : ℕ) :
    let a := mark B y v n child
    (LeafBatch.joint (request B y v n child pos) u).map lowerRows =
      iidList ((Poisson.uniform (Bits a.bits)).map a.sample) u := by
  rw [joint]
  exact batch_cast B y v n child (ProjectForest.empty l) u

theorem request_tree (j w : ℕ) :
    let u := arrivals l 0 w
    let q := request B y v n child pos
    SplitPaths.tree j l w (prepared B y v n child).read =
      (LeafBatch.joint q u).bind fun xs =>
        (SplitPaths.routeWords j u).map (SplitPaths.collect q.M j (cap l 0 w) xs) :=
  joint_tree (request B y v n child pos) j w

theorem zeros {α : Type} (x : α) (u : ℕ) :
    iidList (PMF.pure x) u = PMF.pure (List.replicate u x) := by
  induction u with
  | zero => rw [iidList_zero]; rfl
  | succ u ih =>
    rw [iidList_succ, PMF.pure_bind, ih, PMF.pure_map, List.replicate_succ]

/-- The fallback consumes no mark bits. Its independent routing tape
is still drawn for the full number of arrivals. -/
theorem empty_tree (j w : ℕ) :
    let u := arrivals l 0 w
    let M := ProjectForest.empty l
    SplitPaths.tree j l w (prepared B y v n []).read =
      (SplitPaths.routeWords j u).map
        (SplitPaths.collect M j (cap l 0 w) (List.replicate u 0)) := by
  intro u M
  have e : (prepared B y v n []).read M = Function.const _ (0 : Vec (15*0+l)) := rfl
  rw [fresh j w _ M, e, PMF.map_const, zeros, PMF.pure_bind]

#print axioms request
#print axioms replicate_law
#print axioms joint
#print axioms keyed
#print axioms joint_tree
#print axioms fresh_batch
#print axioms request_reader
#print axioms request_fields
#print axioms request_law
#print axioms request_tree
#print axioms empty_tree

end CVPRelease.EmitCast
