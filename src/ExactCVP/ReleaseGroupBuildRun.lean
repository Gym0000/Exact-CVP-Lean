import ExactCVP.ReleaseGroupBuildResult

/-! # Composition starting from the raw input arrays -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {W : Window}

theorem finish_run (b : Space x u r v m n) (q : Room W x u r v m n w)
    (old : Rows (plan x r v m n) C A Y h p s) :
    let l := plan x r v m n
    Runs W (.seq (block orderOps) GroupOrder.groupOrder) s (11 + GroupOrder.ticks r n)
      (orderRegs ∪ l.orderWrites r (groups A p)) (Built l C A Y h p) := by
  let l := plan x r v m n
  obtain ⟨t, path, ptr⟩ := order_exact b q (for_order old.material old.other)
  have first := path.runs (post := OrderPointers l r n) ptr
  dsimp only
  rw [groups_eq]
  apply first.seq
  intro y fr args
  have ready := old.keep b (adapter_keeps l) fr
  apply (GroupOrder.groupOrder_run (order_layout b q) (GroupSlice.packed_lt A p)
    (ready.orderInput args)).result
  intro z frame order
  exact ⟨ready.keep b (sort_keeps b _) frame, order, (frame _ (sort_free b _)).trans args.free⟩

/-- The sole preconditions on memory are the scalar arguments and original
data. Neither adapter obtains a value from any uninitialized cell. -/
theorem build_core (b : Space x u r v m n) (q : Room W x u r v m n w)
    (e : Entry x C A Y h p s) (a : Bounds w C A Y h) :
    Runs W buildText s (ticks r v m n) (writes x r v m n (groups A p))
      (Built (plan x r v m n) C A Y h p) := by
  let l := plan x r v m n
  obtain ⟨_, path, ptr⟩ := row_exact b q e.ports
  have first := path.runs (post := RowPointers l) ptr
  unfold buildText ticks writes Plan.writes
  apply first.seq
  intro t fr args
  obtain ⟨_, loops, rows⟩ := rows_exact b q (e.keep b (protect_row x) fr) args a
  apply (loops.runs (post := Rows l C A Y h p) rows).seq
  intro y _ old
  exact finish_run b q old

/-- General compositional interface for a common enclosing window. -/
theorem build_run (b : Space x u r v m n) (q : Room W x u r v m n w)
    (e : Entry x C A Y h p s) (a : Bounds w C A Y h) :
    Runs W buildText s (ticks r v m n) (writes x r v m n (groups A p))
      (Result x C A Y h p s) :=
  (build_core b q e a).result fun _ fr out =>
    ⟨out, e.keep b (protect b _) fr, preserved b fr⟩

/-- No envelope premise is needed in the local window. -/
theorem run_local (b : Space x u r v m n) (e : Entry x C A Y h p s) (a : Bounds w C A Y h) :
    Runs (window x u r v m n w) buildText s (ticks r v m n)
      (writes x r v m n (groups A p)) (Result x C A Y h p s) :=
  build_run b (local_room ..) e a

/-- A footprint and a step budget independent of key collisions. -/
theorem build_uniform (b : Space x u r v m n) (q : Room W x u r v m n w)
    (e : Entry x C A Y h p s) (a : Bounds w C A Y h) :
    Runs W buildText s ((r+v+1)*rate m n) (writes x r v m n r) (Result x C A Y h p s) := by
  refine (build_run b q e a).mono ?_ (ticks_le ..) (fun _ _ d => d)
  apply Finset.union_subset_union (Finset.Subset.refl _)
  apply Finset.union_subset_union (Finset.Subset.refl _)
  apply Finset.union_subset_union (Finset.Subset.refl _)
  intro i hi
  rw [Plan.orderWrites, GroupOrder.mem_writes] at hi ⊢
  have := groups_le A p
  omega

/-- PrefixIn holds for the actual step count, which may be strictly below
the instruction budget of the radix and descriptor code. -/
theorem build_path (b : Space x u r v m n) (q : Room W x u r v m n w)
    (e : Entry x C A Y h p s) (a : Bounds w C A Y h) :
    ∃ z k, k ≤ ticks r v m n ∧
      ExactRun W buildText s z k (writes x r v m n (groups A p)) ∧
      Result x C A Y h p s z := by
  obtain ⟨z, k, steps, bound, value, frame, pre⟩ := build_run b q e a
  exact ⟨z, k, bound, ⟨steps, frame, pre⟩, value⟩

#print axioms finish_run
#print axioms build_core
#print axioms build_run
#print axioms run_local
#print axioms build_uniform
#print axioms build_path

end CVPRelease.GroupBuild
