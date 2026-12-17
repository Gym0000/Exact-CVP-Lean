import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseProjectForest
import ExactCVP.ReleaseRecPlan
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseLevelBits

/-!
# Reading a projection spine against one rational input

A frame addresses the original columns by its start offset. The outgoing
table dimension is the remaining rank, which may equal the incoming rank
at the first call. Rank transport preserves row order and multiplicities.
-/

namespace CVPRelease.SpineLaw

open CVP.IntegerAveraging (Vec)
open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame Follows Context)
open Projector (Problem)

variable {p n l k : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {f g : Frame n}

abbrev Rows (l : ℕ) := List (Vec l)
abbrev Table := List (List ℤ)
abbrev History := List Table

/-- Row delimiters distinguish a single empty row from an empty table. -/
def erase {l : ℕ} (xs : Rows l) : Table := xs.map List.ofFn

/-- Total decoding. Only rows of the specified width arise in the fold. -/
def decodeRow (l : ℕ) (row : List ℤ) : Vec l :=
  fun i => if h : i.val < row.length then row[i.val]'h else 0

def read (l : ℕ) (xs : Table) : Rows l := xs.map (decodeRow l)

def Width (l : ℕ) (xs : Table) : Prop := ∀ row ∈ xs, row.length = l

theorem width_erase (xs : Rows l) : Width l (erase xs) := by
  intro row h
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  exact List.length_ofFn

theorem read_erase (xs : Rows l) : read l (erase xs) = xs := by
  have eq : (decodeRow l ∘ (List.ofFn : Vec l → List ℤ)) = id := by
    funext x i
    rw [Function.comp_apply, decodeRow, dite_eq_left (by simp), List.getElem_ofFn]
    rfl
  rw [read, erase, List.map_map]
  exact (congrArg (fun h => xs.map h) eq).trans (List.map_id _)

theorem erase_read {xs : Table} (h : Width l xs) : erase (read l xs) = xs := by
  rw [erase, read, List.map_map]
  refine Eq.trans ?_ (List.map_id xs)
  apply List.map_congr_left
  intro row mem
  have len := h row mem
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  change i < row.length at hj
  simp only [Function.comp_apply, List.getElem_ofFn, id_eq, decodeRow]
  rw [dite_eq_left hj]

theorem flatten_erase (xs : Rows l) : (erase xs).flatten = ForestArgs.rowWords xs :=
  (List.flatMap_def ..).symm

/-- Explicit coordinate transport between two descriptions of the same rank. -/
def reindex (h : k = l) (xs : Rows l) : Rows k := xs.map fun x => x ∘ Fin.cast h

theorem erase_reindex (h : k = l) (xs : Rows l) : erase (reindex h xs) = erase xs := by
  subst k
  change erase (xs.map id) = _
  rw [List.map_id]

theorem read_reindex (h : k = l) (xs : Table) : read k xs = reindex h (read l xs) := by
  subst k
  exact (List.map_id _).symm

/-- The singleton returned by a full cut, including an initial rank of zero. -/
def terminal : Table := [[]]

theorem erase_terminal (h : l = 0) :
    erase ([fun _ => 0] : Rows l) = terminal := by
  subst l
  rfl

/-- The one source of basis and target for a recorded frame. -/
def atFrame (A : Spec.Basis p n) (t : Fin p → ℚ) (f : Frame n) : Problem p :=
  (⟨n, A, t⟩ : Problem p).cut f.start

/-- The target squared scale that this frame passes to its successor. -/
def goalSq (f : Frame n) : ℚ := Pick.qSq f.variance n f.result.index

theorem first (A : Spec.Basis p n) (t : Fin p → ℚ) (v : ℚ) :
    atFrame A t (Spine.call (gsLengthSq A) 0 v n) = ⟨n, A, t⟩ :=
  Problem.cut_zero _

theorem step_eq (ctx : Context (gsLengthSq A) n f) :
    Projector.step (Projector.image A f.start) f.variance n = f.result := by
  rw [Projector.step_image, show Projector.squares A = gsLengthSq A from
    funext (Projector.squares_eq A)]
  exact ctx.computed.symm

theorem initial_step (A : Spec.Basis p n) (v : ℚ) :
    (Spine.call (gsLengthSq A) 0 v n).result = Projector.step A v n := by
  rw [Spine.initial_result, Projector.step, show Projector.squares A = gsLengthSq A from
    funext (Projector.squares_eq A)]

theorem child_rank (ctx : Context (gsLengthSq A) n f) :
    f.cols - (Projector.step (Projector.image A f.start) f.variance n).cut.val = f.remaining := by
  rw [step_eq ctx]
  exact f.remaining_eq.symm

theorem next_problem (A : Spec.Basis p n) (t : Fin p → ℚ) (edge : Follows f g) :
    (atFrame A t f).cut f.cut = atFrame A t g := by
  rw [atFrame, atFrame, Problem.cut_cut, edge.start]
  rfl

theorem image_cast (A : Spec.Basis p n) {a d : ℕ} (same : a = d)
    (ha : l = n-a) (hd : l = n-d) :
    (Projector.image A a).submatrix id (Fin.cast ha) =
      (Projector.image A d).submatrix id (Fin.cast hd) := by
  subst d
  rfl

theorem next_basis (A : Spec.Basis p n) (edge : Follows f g) :
    Projector.image (Projector.image A f.start) f.cut =
      (Projector.image A g.start).submatrix id (Fin.cast (f.remaining_eq.symm.trans edge.cols.symm)) := by
  rw [Projector.image_image]
  exact image_cast A edge.start.symm _ _

theorem next_target (A : Spec.Basis p n) (t : Fin p → ℚ) (edge : Follows f g) :
    projectOff (Projector.image A f.start) f.cut (projectOff A f.start t) =
      projectOff A g.start t := by
  rw [Projector.projectOff_image, edge.start]
  rfl

theorem next_step (ctx : Context (gsLengthSq A) n f) (edge : Follows f g)
    (t : Fin p → ℚ) :
    (atFrame A t f).cut (Projector.step (atFrame A t f).basis f.variance n).cut.val =
      atFrame A t g := by
  have eq : Projector.step (atFrame A t f).basis f.variance n = f.result := step_eq ctx
  rw [eq]
  exact next_problem A t edge

/-- Supply the same cumulative projection to the field and width estimates. -/
theorem chain_input {W : ℕ} (h : LevelBits.ChainInput n W A t)
    (ctx : Context (gsLengthSq A) n f) :
    LevelBits.ChainInput n W (atFrame A t f).basis (atFrame A t f).target :=
  h.suffix ctx.bounded

/-- Integer data after one cumulative Gram run represents this very frame.
The denominator is shared by its matrix and its target. -/
theorem cleared {X : GramCore.Data p n} {y : GramCore.Column p} {D : ℤ}
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (ctx : Context (gsLengthSq A) n f) :
    let d := GramRebase.scale X y D f.start
    0 < d ∧ QueryRAM.Represents (GramRebase.projected X y f.start) d (atFrame A t f).basis ∧
      GramCore.cast (GramCore.run X y f.start).target = (d : ℚ) • (atFrame A t f).target :=
  rep.at_cut full ctx.bounded

#print axioms Rows
#print axioms Table
#print axioms History
#print axioms Width
#print axioms erase
#print axioms decodeRow
#print axioms read
#print axioms reindex
#print axioms terminal
#print axioms atFrame
#print axioms goalSq
#print axioms width_erase
#print axioms flatten_erase
#print axioms erase_reindex
#print axioms read_reindex
#print axioms erase_terminal
#print axioms first
#print axioms step_eq
#print axioms initial_step
#print axioms child_rank
#print axioms next_problem
#print axioms image_cast
#print axioms next_target
#print axioms read_erase
#print axioms erase_read
#print axioms next_basis
#print axioms next_step
#print axioms chain_input
#print axioms cleared

end CVPRelease.SpineLaw
