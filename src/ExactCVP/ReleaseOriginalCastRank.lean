import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseGeneralForest
import ExactCVP.ReleaseGridArgs
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseFlagStage

/-!
# One rectangular input at the two column counts

The type equality is used for indexing only. The Gram data, the table of
children and the raw output are in their original physical order.
-/

namespace CVPRelease.OriginalCast

open Spec (Basis)
open SpineLaw (Rows rank reindex)
open GramCore (Data Column)
open LinftySVP.Algorithm (Memory)
open PickScan (Fraction)

variable {m n l d a f g ch G : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}
  {u : Memory} {p : Fraction}

abbrev width (n d : ℕ) := 15*d + (n-15*d)

/-- Keep the equality used in executable casts free of extensionality. -/
theorem widen (hd : 15*d ≤ n) : width n d = n := by
  have cancel (x y : ℕ) : x+y-x = y := by
    induction x with
    | zero => exact Nat.zero_add _
    | succ x ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]
  obtain ⟨r, hr⟩ := Nat.le.dest hd
  subst n
  exact congrArg (Nat.add (15*d)) (cancel _ _)

/-- The original controller has confidence four and reads the original index. -/
abbrev args (B : Basis m n) (q : ℚ) (d a f : ℕ) :=
  ForestArgs.listArgs n d a (Projector.step B q n).index f

theorem args_eq (B : Basis m n) (q : ℚ) (d a f : ℕ) :
    args B q d a f = SpineBudget.original B q d a f := rfl

def basis (e : l = n) (B : Basis m n) : Basis m l :=
  fun i j => B i (Fin.cast e j)

def columns (e : l = n) (B : Basis m n) (t : Fin m → ℚ) : Data m l :=
  GramScale.columns B t ∘ Fin.cast e

def rhs (B : Basis m n) (t : Fin m → ℚ) : Column m := GramScale.rhs B t

def cut (e : l = n) (B : Basis m n) (q : ℚ) :=
  (Projector.step (basis e B) q n).cut.val

/-- The three arrays and their single denominator come from the original cache. -/
def cached (e : l = n) (B : Basis m n) (t : Fin m → ℚ) : LevelReuse.Cache l :=
  let c := LevelReuse.prepare B t
  ⟨c.denominator, c.before ∘ Fin.cast e,
    fun i j => c.entries (Fin.cast e i) (Fin.cast e j), c.target ∘ Fin.cast e⟩

theorem cut_eq (e : l = n) (B : Basis m n) (q : ℚ) :
    cut e B q = (Projector.step B q n).cut.val := by
  subst l
  rfl

theorem index_eq (e : l = n) (B : Basis m n) (q : ℚ) :
    (Projector.step B q n).index = (Projector.step (basis e B) q n).index := by
  subst l
  rfl

theorem cut_le (e : l = n) (B : Basis m n) (q : ℚ) : cut e B q ≤ l :=
  Nat.le_of_lt_succ (Projector.step (basis e B) q n).cut.isLt

theorem residual (e : l = n) (B : Basis m n) (q : ℚ) : l - cut e B q = rank B q :=
  congrArg₂ Nat.sub e (cut_eq e B q)

def child (e : l = n) (B : Basis m n) (q : ℚ) (C : Rows (rank B q)) :
    Rows (l - cut e B q) := reindex (residual e B q) C

def roots (e : l = n) (xs : Rows l) : Rows n := reindex e.symm xs

theorem child_length (e : l = n) (C : Rows (rank B q)) :
    (child e B q C).length = C.length := List.length_map _

theorem roots_length (e : l = n) (xs : Rows l) : (roots e xs).length = xs.length :=
  List.length_map _

theorem child_words (e : l = n) (C : Rows (rank B q)) :
    ForestArgs.rowWords (child e B q C) = ForestArgs.rowWords C :=
  SpineLaw.row_words _ C

theorem roots_words (e : l = n) (xs : Rows l) :
    ForestArgs.rowWords (roots e xs) = ForestArgs.rowWords xs :=
  SpineLaw.row_words _ xs

theorem full_cast (e : l = n) (full : LinearIndependent ℚ B.col) :
    LinearIndependent ℚ (basis e B).col := by
  subst l
  exact full

theorem represents (e : l = n) (B : Basis m n) (t : Fin m → ℚ) :
    GramRebase.Represents (columns e B t) (rhs B t) (Twice.inputDen B t) (basis e B) t := by
  subst l
  exact GramRebase.original B t

/-- The scale is independent of the chosen type for the column indices. -/
theorem scale_eq (e : l = n) (B : Basis m n) (t : Fin m → ℚ) :
    Twice.inputDen (basis e B) t = Twice.inputDen B t ∧
    GramScale.columns (basis e B) t = columns e B t ∧
    GramScale.rhs (basis e B) t = rhs B t ∧
    (cached e B t).denominator = Twice.inputDen B t := by
  subst l
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem cache_eq (e : l = n) (B : Basis m n) (t : Fin m → ℚ) :
    GramRebase.cache (Twice.inputDen B t) (columns e B t) (rhs B t) = cached e B t := by
  subst l
  rfl

theorem prepare_eq (e : l = n) (B : Basis m n) (t : Fin m → ℚ) :
    cached e B t = LevelReuse.prepare (basis e B) t := by
  subst l
  rfl

theorem canonical (e : l = n) (B : Basis m n) (t : Fin m → ℚ) :
    GramRebase.cache (Twice.inputDen B t) (columns e B t) (rhs B t) =
      LevelReuse.prepare (basis e B) t :=
  (cache_eq e B t).trans (prepare_eq e B t)

theorem packed (e : l = n)
    (h : GramRAM.Packed u g (GramScale.columns B t) (GramScale.rhs B t)) :
    GramRAM.Packed u g (columns e B t) (rhs B t) := by
  subst l
  exact h

theorem materialized (e : l = n) (h : CacheRAM.Materialized G (LevelReuse.prepare B t) u) :
    CacheRAM.Materialized G
      (GramRebase.cache (Twice.inputDen B t) (columns e B t) (rhs B t)) u := by
  subst l
  exact h

theorem table (e : l = n) {C : Rows (rank B q)} (h : Edge.TableAt u ch C.get) :
    Edge.TableAt u ch (child e B q C).get := by
  subst l
  change Edge.TableAt u ch (reindex rfl C).get
  rw [SpineLaw.reindex_self]
  exact h

theorem layout (e : l = n) {C : Rows (rank B q)}
    (h : WindowTable.Layout g ch f m n (Projector.step B q n).cut.val C.length) :
    WindowTable.Layout g ch f m l (cut e B q) (child e B q C).length := by
  rw [child_length, cut_eq, e]
  exact h

theorem controller (e : l = n) {xs : Rows l} {left : ℕ}
    (h : AppendRoots.Controller f left xs u) :
    AppendRoots.Controller f left (roots e xs) u := by
  subst l
  change AppendRoots.Controller f left (reindex rfl xs) u
  rw [SpineLaw.reindex_self]
  exact h

theorem readback (e : l = n) (u : Memory) :
    roots e (AppendRoots.readback l u) = AppendRoots.readback n u := by
  subst l
  change reindex rfl _ = _
  rw [SpineLaw.reindex_self]
  rfl

#print axioms widen
#print axioms args
#print axioms basis
#print axioms columns
#print axioms rhs
#print axioms cut
#print axioms cached
#print axioms child
#print axioms roots
#print axioms scale_eq
#print axioms canonical
#print axioms materialized
#print axioms table
#print axioms controller
#print axioms readback

end CVPRelease.OriginalCast
