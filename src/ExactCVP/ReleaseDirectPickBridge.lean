import ExactCVP.ReleaseDirectPickReturn

/-! # Handoff from the actual returned list, including all width and capacity facts -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)
open FlagImage (Local)
open CorrSpace (Plan)
open ListFuel (actual)

variable {m n p a d x y : ℕ} {H : Program} {A : Basis m n} {t : Fin m → ℚ}
  {us raw : List (Coeff n)} {b q : ℤ} {s z : State} {plan : Plan}

variable {D : Site} {xs : List (Coeff n)} {v : Memory}

def digits (plan : Plan) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (d x y : ℕ) :=
  ListReturn.digits A t raw us (actual plan A d x y).cap

theorem output_le (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d x y : ℕ) (b q : ℤ) :
    let ys := CleanList.survivors A t us raw (CleanList.cap A d ((x:ℚ)/y))
    let out := output A t us raw a d x y b q
    out.length ≤ ys.length ∧ out ⊆ ys := by
  intro ys out
  have sub : out.Sublist (CleanList.representatives A t ys) := by
    unfold out output
    rw [← CleanList.program_eq]
    unfold CleanList.program CleanList.checked
    dsimp only
    split
    · unfold CleanList.trim
      split
      · exact List.nil_sublist _
      · exact List.filter_sublist
    · exact List.nil_sublist _
  have len : (CleanList.representatives A t ys).length ≤ ys.length := by
    rw [← (Represent.canonical A t).count ys]
    exact Represent.ids_le ys
  refine ⟨sub.length_le.trans len,fun c hc => ?_⟩
  have mem := sub.subset hc
  rw [CleanList.representatives_eq] at mem
  exact CVP.NearTable.representatives_subset A t mem

theorem output_fit (plan : Plan) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d x y : ℕ) (b q : ℤ) :
    FitsInput (digits plan A t us raw d x y) A t (output A t us raw a d x y b q) := by
  apply Represent.wire_fits
  intro c hc
  exact (CorrPass.coordinate_width A t us raw (actual plan A d x y).cap).2 c
    ((output_le A t us raw a d x y b q).2 hc)

theorem output_count (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d x y : ℕ) (b q : ℤ) :
    (output A t us raw a d x y b q).length ≤ raw.length :=
  (output_le A t us raw a d x y b q).1.trans (List.length_filterMap_le ..)

/-- The upper endpoint of the returned array was reserved for the full
survivor count, even on an empty return caused by the final cutoff. -/
theorem returned_layout (h : ListFuel.Start plan A t us raw p a d x y b q s) :
    let D := returned plan A t us raw a d x y b q
    let out := output A t us raw a d x y b q
    Bounds D m n out.length ∧ plan.free ≤ D.rows ∧ 265 ≤ D.rows ∧ D.rows ≤ D.free := by
  intro D out
  let c := actual plan A d x y
  let desc := ListReturn.layout c A t us raw a d b q
  let k := (CleanList.survivors A t us raw c.cap).length
  have le : out.length ≤ k := (output_le A t us raw a d x y b q).1
  have atEnd : D.free = D.rows+k*n := rfl
  have ge : plan.free + 10 ≤ desc.free := by
    change c.free + 10 ≤ c.stop m n us.length raw.length
    unfold Plan.stop Plan.table Plan.gap Plan.y Plan.x Plan.current Plan.base
    omega
  have start : desc.free ≤ D.rows := by
    change desc.free ≤ CleanSetup.dst desc k n
    simp only [CleanSetup.dst,CleanSetup.params,CleanSetup.bases,Nat.add_assoc]
    exact Nat.le_add_right ..
  have old := h.bounds.high
  have hi : plan.free ≤ D.free := by omega
  refine ⟨⟨by omega,h.matrixHigh,h.targetHigh,?_,h.bounds.matrixEnd.trans hi,
    h.bounds.targetEnd.trans hi⟩,by omega,by omega,by omega⟩
  rw [atEnd]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

/-- These four registers have the same meanings in ListFuel.Start and at
the actual list exit. This does not prescribe the contents of 165 through 168. -/
structure Sources (D : Site) (m n : ℕ) (v : Memory) : Prop where
  dim : v 120 = (m:ℤ)
  stride : v 121 = (n:ℤ)
  matrix : v 122 = (D.matrix:ℤ)
  target : v 123 = (D.target:ℤ)

structure Ready (D : Site) (A : Basis m n) (t : Fin m → ℚ) (xs : List (Coeff n))
    (v : Memory) : Prop where
  list : ListExit D xs v
  bounds : Bounds D m n xs.length
  matrix : TableAt v D.matrix (clearedX A t)
  target : RowAt v D.target (clearedV A t)
  src : Sources D m n v

theorem ready (h : ListFuel.Start plan A t us raw p a d x y b q s)
    (fr : Original plan s.mem v)
    (ret : ListExit (returned plan A t us raw a d x y b q) (output A t us raw a d x y b q) v) :
    Ready (returned plan A t us raw a d x y b q) A t (output A t us raw a d x y b q) v := by
  obtain ⟨mx,ty,_⟩ := h.pointers
  refine ⟨ret,(returned_layout h).1,
    FlagBank.table h.matrix h.matrixHigh h.bounds.matrixEnd fr.high,?_,
    ⟨(fr.bank 120 (by unfold Saved; omega)).trans h.grid.rows,
     (fr.bank 121 (by unfold Saved; omega)).trans h.grid.cols,
     (fr.bank 122 (by unfold Saved; omega)).trans mx,
     (fr.bank 123 (by unfold Saved; omega)).trans ty⟩⟩
  intro i
  exact (fr.high _ (h.targetHigh.trans (Nat.le_add_right ..))
    ((Nat.add_lt_add_left i.isLt _).trans_le h.bounds.targetEnd)).trans (h.target i)

theorem Ready.input (r : Ready D A t xs v) (a : Instance D m n v) :
    Input D A t xs v :=
  ⟨r.bounds,⟨a,r.list.count,r.list.source,r.list.free⟩,r.list.rows,r.matrix,r.target,r.list.tail⟩

theorem Original.instance (fr : Original plan s.mem v) (a : Instance D m n s.mem) :
    Instance D m n v :=
  ⟨(fr.bank 165 (by unfold Saved; omega)).trans a.dim,
   (fr.bank 166 (by unfold Saved; omega)).trans a.stride,
   (fr.bank 167 (by unfold Saved; omega)).trans a.matrix,
   (fr.bank 168 (by unfold Saved; omega)).trans a.target⟩

#print axioms output_le
#print axioms output_fit
#print axioms returned_layout
#print axioms ready
#print axioms Ready.input
#print axioms Original.instance

end CVPRelease.DirectPick
