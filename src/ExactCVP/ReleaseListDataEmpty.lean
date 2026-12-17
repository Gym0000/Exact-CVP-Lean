import ExactCVP.ReleaseListDataRequests

/-!
# A supported empty raw list at the scheduled split

Fix all original-tree tape bits to false. The sampler may depend on
the entire shear matrix and on any preceding child table. The side bit
alone ensures that no pair can meet at the root.
-/

namespace CVPRelease.ListData

open Spec (Basis Coeff)
open RootReturn (Data)
open RecPlan (fair)
open Front (Bits)
open SpineBudget (backwards)

namespace Boundary

variable {m n d k l : ℕ}

/-- All chunks of a constant tape decode to the same value. -/
theorem constant_chunk {α : Type} (f : Bits k → α) (b : Bool) (r : ℕ) {x : α}
    (hx : x ∈ Front.readList f r (fun _ => b)) : x = f (fun _ => b) := by
  induction r with
  | zero => simp [Front.readList] at hx
  | succ r ih =>
    rw [Front.readList, List.mem_cons] at hx
    exact hx.elim id ih

/-- This holds for arbitrary split depth and allowance and for the
matrix-dependent reader of the original forest. -/
theorem one_sided (split : Front.Split d l n) (order : Front.Order d l n)
    (j a w R : ℕ) (sample : Front.Sampler d l n k) :
    Front.execute split order j a w R sample (fun _ => false) = [] := by
  rw [Front.execute, Front.runForest, Front.readHistory, List.flatMap_eq_nil_iff]
  intro trial ht
  rw [constant_chunk _ false R ht, Front.runTree]
  apply TableRows.loop_left _ _ _ _ _ (fun _ => rfl)
  let M := Front.readMatrix (15*d) l (fun _ => false)
  change ∀ x ∈ Front.readList (Front.readRecord (Front.groupBits j) (sample M) j)
    (Front.arrivals n d w) (fun _ => false), x.rootDigit.2 = false
  intro x hx
  rw [constant_chunk _ false _ hx]
  cases j <;> rfl

theorem empty_root (eq : 15*d+l = n) (A : Basis m n) (t : Fin m → ℚ)
    (r : ℚ) (a : ℕ) (z : SpineLaw.Table) :
    [] ∈ (SpineBudget.root fair eq A t r a z).support := by
  subst n
  change [] ∈ (Forest.forest A t r fair (15*d+l) a (ForestInput.count (15*d+l) 4)
    (SpineLaw.read (SpineLaw.rank A r) z)).support
  simp only [Forest.forest, PMF.monad_map_eq_map]
  exact (PMF.mem_support_map_iff ..).mpr
    ⟨fun _ => false, TableRows.uniform_mem _, one_sided ..⟩

end Boundary

variable {m n L : ℕ} {c : CVP.Parameters.Schedule} {D : Data m n}

/-- Empty output is in support for every certified request, even
conditional on any supported history of the backward reader. -/
theorem Bounds.empty_after (h : Bounds c D L) {hist : SpineLaw.History}
    (mem : hist ∈ (SpineLaw.joint fair D.A D.t (SpineLaw.confidence n)
      (backwards D.A ((D.x : ℚ) / D.y))).support) :
    (hist, []) ∈ (SpineBudget.request fair h.original.split D.A D.t ((D.x : ℚ) / D.y) D.a
      (backwards D.A ((D.x : ℚ) / D.y))).support :=
  (SpineBudget.request_iff h.original.split).mpr
    ⟨mem, Boundary.empty_root h.original.split D.A D.t _ D.a (SpineLaw.top hist)⟩

/-- The movement list is nonempty even on a run that emits no roots.
The empty return uses exactly the original descriptor. -/
theorem Bounds.empty (h : Bounds c D L) :
    0 < D.us.length ∧
    [] ∈ (GeneralForest.run fair D.d D.A D.t ((D.x : ℚ) / D.y) D.a
      (ForestInput.count n 4) 6).support ∧
    FinishRate.rowWidth ([] : List (Coeff n)) = 0 ∧ D.out [] = [] ∧ D.answer [] = 0 := by
  obtain ⟨hist, mem⟩ := (SpineLaw.joint fair D.A D.t (SpineLaw.confidence n)
    (backwards D.A ((D.x : ℚ) / D.y))).support_nonempty
  refine ⟨h.toMoveBounds.nonempty, ?_, rfl, D.empty⟩
  exact (SpineBudget.raw_iff h.original.law h.original.split (a := D.a) (zs := [])).mpr
    ⟨hist, h.empty_after mem⟩

#print axioms Boundary.constant_chunk
#print axioms Boundary.one_sided
#print axioms Boundary.empty_root
#print axioms Bounds.empty_after
#print axioms Bounds.empty

end CVPRelease.ListData
