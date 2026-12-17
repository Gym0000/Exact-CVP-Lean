import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseProjectForest
import ExactCVP.ReleaseSplitForest
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseAuxReader
import ExactCVP.ReleaseTreeHead

/-!
# The projected series reader in physical coordinates

The column count changes twice. The full basis gains an empty prefix,
then the child has the residual rank of the window on that basis.
The equality for the child uses the computed cut on each side.
-/

namespace CVPRelease.EmitCast

open CVP.BinaryFiber (Maps)
open CVP.IntegerAveraging (Vec)
open SpineLaw (Rows reindex depth)

variable {p k l : ℕ}

/-- The physical column numbering has an empty shear prefix. -/
theorem rank (l : ℕ) : 15*0+l = l := Nat.zero_add l

def widen (B : Spec.Basis p l) : Spec.Basis p (15*0+l) :=
  fun i j => B i (Fin.cast (rank l) j)

/-- Drop the empty prefix on a single returned row. -/
def lower (x : Vec (15*0+l)) : Vec l := x ∘ Fin.cast (rank l).symm

def lowerRows (xs : Rows (15*0+l)) : Rows l := reindex (rank l).symm xs

theorem lowerRows_eq (xs : Rows (15*0+l)) : lowerRows xs = xs.map lower := rfl

theorem lower_words (xs : Rows (15*0+l)) :
    ForestArgs.rowWords (lowerRows xs) = ForestArgs.rowWords xs :=
  SpineLaw.row_words _ _

theorem lower_count (xs : Rows (15*0+l)) : (lowerRows xs).length = xs.length :=
  List.length_map _

theorem lower_erase (xs : Rows (15*0+l)) :
    SpineLaw.erase (lowerRows xs) = SpineLaw.erase xs :=
  SpineLaw.erase_reindex _ _

theorem lower_flatten (xss : List (Rows (15*0+l))) :
    lowerRows xss.flatten = (xss.map lowerRows).flatten := by
  exact List.map_flatten

theorem select_cast (e : k = l) (B : Spec.Basis p l) (y : Fin p → ℚ) (δ : ℚ)
    (xs : Rows k) :
    reindex e.symm (TableRows.select (TableRows.score (B.submatrix id (Fin.cast e)) y) δ xs) =
      TableRows.select (TableRows.score B y) δ (reindex e.symm xs) := by
  subst k
  rw [SpineLaw.reindex_self]
  rfl

/-- Move a factory result without changing its tape size. -/
def castMark (e : k = l) (r : AuxReader.Mark k) : AuxReader.Mark l :=
  ⟨r.bits, fun x => r.sample x ∘ Fin.cast e.symm⟩

/-- Eliminate the equality in the *factory*, before applying it to the
basis, cut proof, tape parameters and dependent list of coefficient rows. -/
theorem factory (e : k = l) (F : AuxReader.Factory p k) (B : Spec.Basis p l)
    (y : Fin p → ℚ) (v : ℚ) (n : ℕ) (child : Rows (l-(Projector.step B v n).cut.val)) :
    let C := B.submatrix id (Fin.cast e)
    let z := Projector.step B v n
    let u := Projector.step C v n
    (Eq.mp (congrArg (AuxReader.Factory p) e) F) B z.cut.val (Nat.le_of_lt_succ z.cut.isLt)
        y v n z.index (depth n z.index + 1) child =
      castMark e (F C u.cut.val (Nat.le_of_lt_succ u.cut.isLt) y v n u.index
        (depth n u.index + 1) (reindex (SpineLaw.residual_cast e B v n) child)) := by
  subst k
  have h : reindex (SpineLaw.residual_cast (rfl : l = l) B v n) child = child :=
    congrFun SpineLaw.reindex_self child
  dsimp only
  rw [h]
  rfl

variable (B : Spec.Basis p l) (y : Fin p → ℚ) (v : ℚ) (n : ℕ)

/-- Residual ranks on the widened basis and on the projected basis. -/
theorem residual :
    15*0+l-(Projector.step (widen B) v n).cut.val = l-(Projector.step B v n).cut.val := by
  have changeRank {k : ℕ} (e : k = l) :
      k-(Projector.step (fun i j => B i (Fin.cast e j)) v n).cut.val =
        l-(Projector.step B v n).cut.val := by
    subst k
    rfl
  exact changeRank (rank l)

def childRows (child : Rows (l-(Projector.step B v n).cut.val)) :
    Rows (15*0+l-(Projector.step (widen B) v n).cut.val) :=
  reindex (residual B v n) child

variable (child : Rows (l-(Projector.step B v n).cut.val))

theorem child_words :
    ForestArgs.rowWords (childRows B v n child) = ForestArgs.rowWords child :=
  SpineLaw.row_words _ _

theorem child_count : (childRows B v n child).length = child.length := List.length_map _

theorem window :
    let u := Projector.step (widen B) v n
    let z := Projector.step B v n
    u.index = z.index ∧ u.cut.val = z.cut.val ∧ u.variance = z.variance :=
  SpineLaw.step_cast (rank l) B v n

theorem depth_eq : Forest.depth (widen B) v n = depth n (Projector.step B v n).index :=
  congrArg (depth n) (window B v n).1

/-- This is the reader used by the physical forest, with its own window. -/
def prepared : TableReader.Reader 0 l :=
  let u := Projector.step (widen B) v n
  SeriesRows.prepare (widen B) (Nat.le_of_lt_succ u.cut.isLt) y v n u.index
    (depth n u.index + 1) (childRows B v n child)

/-- The reader requested by the unmodified recursive continuation. -/
def mark : AuxReader.Mark l :=
  let z := Projector.step B v n
  AuxReader.erase p l B z.cut.val (Nat.le_of_lt_succ z.cut.isLt) y v n z.index
    (depth n z.index + 1) child

/-- Equality of dependent samplers, including the tape width, for every
matrix that can reach the reader. -/
theorem erase_eq (M : Maps (15*0) l) :
    let r := prepared B y v n child
    mark B y v n child = ⟨r.count, fun x => lower (r.read M x)⟩ := by
  rw [TableRows.maps_unique M (RationalReader.blanks 0 l)]
  exact factory (rank l) (AuxReader.raw p l) B y v n child

theorem count : (mark B y v n child).bits = (prepared B y v n child).count :=
  congrArg AuxReader.Mark.bits (erase_eq B y v n child (ProjectForest.empty l))

theorem sample (M : Maps (15*0) l) (x : Front.Bits (prepared B y v n child).count) :
    (mark B y v n child).sample (x ∘ Fin.cast (count B y v n child)) =
      lower ((prepared B y v n child).read M x) := by
  have move {a : ℕ} (f : Front.Bits a → Vec l) (r : AuxReader.Mark l)
      (h : r = ⟨a,f⟩) (e : r.bits = a) (b : Front.Bits a) :
      r.sample (b ∘ Fin.cast e) = f b := by
    subst r
    rfl
  exact move _ _ (erase_eq B y v n child M) _ _

theorem empty :
    (prepared B y v n []).count = 0 ∧
    (∀ M x, (prepared B y v n []).read M x = 0) ∧ (mark B y v n []).bits = 0 := by
  rw [count]
  exact ⟨rfl, fun _ _ => rfl, rfl⟩

#print axioms rank
#print axioms widen
#print axioms lower
#print axioms lowerRows
#print axioms castMark
#print axioms childRows
#print axioms prepared
#print axioms mark
#print axioms factory
#print axioms erase_eq
#print axioms sample
#print axioms empty
#print axioms select_cast

end CVPRelease.EmitCast
