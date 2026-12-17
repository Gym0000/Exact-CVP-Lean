import ExactCVP.ReleaseSpineBudgetSupport

/-!
# Transport to kernels which overwrite the shared child

Step correctness is required only at a reachable state and a witnessed
bounded cursor. The proof obtains such a cursor before applying the step
hypothesis. The state does not have to contain the history.
-/

namespace CVPRelease.SpineBudget

open Spine (Frame)
open SpineLaw (Agreement edges rank confidence joint History Table top terminal kernel
  sweep finalTable logged observe Step Matches)
open RecPlan (fair)

variable {S : Type} {p n d a L i : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q margin : ℚ}
    {back : List (Frame n)} {view : S → Table} {step : Step PMF n S} {init : PMF S}

/-- A local, support-restricted hypothesis for a later kernel. It may
use all of the incoming width bounds and the actual controller sizes. -/
def Refines (A : Spec.Basis p n) (t : Fin p → ℚ) (d L : ℕ)
    (back : List (Frame n)) (view : S → Table) (step : Step PMF n S) (init : PMF S) : Prop :=
  ∀ i (hi : i+1 < back.length), ∀ s ∈ (sweep step init (back.take (i+1))).support,
    ∀ h ∈ (joint fair A t (confidence n) (back.take (i+1))).support,
      top h = view s → Cursor A t d L back i (Nat.lt_of_succ_lt hi) h →
      (∀ addr, Emission n d back[i+1] back[i]
        (ForestArgs.emitArgs n back[i].cols back[i].result.index addr)) →
      (step back[i+1] back[i] s).map view =
        kernel fair A t (confidence n) back[i+1] back[i] (view s)

variable (cert : Original A t q margin d a L back) (start : init.map view = PMF.pure terminal)
    (localLaw : Refines A t d L back view step init)

include cert start localLaw

theorem prefix_live (hi : i < back.length) :
    (sweep step init (back.take (i+1))).map view =
      finalTable fair A t (confidence n) (back.take (i+1)) := by
  induction i with
  | zero =>
    cases back with
    | nil => exact (Nat.not_lt_zero _ hi).elim
    | cons g rest => exact start
  | succ i ih =>
    have prior := ih (Nat.lt_of_succ_lt hi)
    unfold finalTable at *
    rw [SpineLaw.sweep_take step init hi,SpineLaw.sweep_take _ _ hi]
    change ((sweep step init (back.take (i+1))).bind (step back[i+1] back[i])).map view =
      (sweep (kernel fair A t (confidence n)) (pure terminal) (back.take (i+1))).bind
        (kernel fair A t (confidence n) back[i+1] back[i])
    rw [PMF.map_bind,← prior,PMF.bind_map]
    apply Flow.bind_on
    intro s hs
    have live : view s ∈ (finalTable fair A t (confidence n) (back.take (i+1))).support := by
      rw [finalTable,← prior]
      exact (PMF.mem_support_map_iff ..).mpr ⟨s,hs,rfl⟩
    rw [← SpineLaw.top_joint] at live
    obtain ⟨h,hm,eq⟩ := (PMF.mem_support_map_iff ..).mp live
    exact localLaw i hi s hs h hm eq (cert.prefixes _ (Nat.lt_of_succ_lt hi) _ hm)
      (emission cert.law cert.allowed (edge_at hi))

/-- This witness is available without physically logging the prefix. -/
theorem reachable_cursor (hi : i < back.length) {s : S}
    (hs : s ∈ (sweep step init (back.take (i+1))).support) :
    ∃ h ∈ (joint fair A t (confidence n) (back.take (i+1))).support,
      top h = view s ∧ Cursor A t d L back i hi h := by
  have eq := prefix_live cert start localLaw hi
  rw [← SpineLaw.top_joint] at eq
  have hm : view s ∈ ((joint fair A t (confidence n) (back.take (i+1))).map top).support := by
    rw [← eq]
    exact (PMF.mem_support_map_iff ..).mpr ⟨s,hs,rfl⟩
  obtain ⟨h,mem,last⟩ := (PMF.mem_support_map_iff ..).mp hm
  exact ⟨h,mem,last,cert.prefixes _ hi _ mem⟩

theorem matches_of_refines : Matches A t (confidence n) back.reverse view step init := by
  apply SpineLaw.matches_at
  intro i hi s hs _
  obtain ⟨h,hm,eq,cur⟩ := reachable_cursor cert start localLaw (Nat.lt_of_succ_lt hi) hs
  exact localLaw i hi s hs h hm eq cur (emission cert.law cert.allowed (edge_at hi))

theorem prefix_transport (hi : i < back.length) :
    let part := back.take (i+1)
    (logged view step init part).map (observe view) = joint fair A t (confidence n) part ∧
    ∀ x ∈ (logged view step init part).support, Cursor A t d L back i hi (observe view x) := by
  have restrict (pre fs : List (Frame n))
      (h : Matches A t (confidence n) (pre ++ fs) view step init) :
      Matches A t (confidence n) fs view step init := by
    induction pre with
    | nil => exact h
    | cons f pre ih => exact ih h.tail
  have all := matches_of_refines cert start localLaw
  rw [SpineLaw.split_at hi] at all
  have eq := SpineLaw.transfer_joint (prefix_trace cert.law hi) start (restrict _ _ all)
  rw [List.reverse_cons,List.reverse_reverse,← List.take_succ_eq_append_getElem hi] at eq
  refine ⟨eq,fun x hx => cert.prefixes _ hi _ ?_⟩
  rw [← eq]
  exact (PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩

/-- The complete stateful run has the exact joint ledger, including
every captured child and the adaptive tape charge on the same outcome. -/
theorem stateful :
    (logged view step init back).map (observe view) = joint fair A t (confidence n) back ∧
    (sweep step init back).map (SpineLaw.read (rank A q) ∘ view) =
      RecPlan.build fair n (confidence n) A t q ∧
    ∀ x ∈ (logged view step init back).support,
      let h := observe view x
      HistoryBounds A t q (confidence n) d back h ∧
      auxBits A t back h ≤ recordLimit n d * tapeUnit n L ∧
      ∀ base addr, measure base back (original A q d a addr) h ≤ budget n d a := by
  obtain ⟨eq,typed⟩ := cert.law.stateful start (matches_of_refines cert start localLaw)
  rw [← cert.law.history] at eq
  refine ⟨eq,typed,?_⟩
  intro x hx h
  have mem : h ∈ (joint fair A t (confidence n) back).support := by
    rw [← eq]
    exact (PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩
  have paid := cert.histories _ mem
  exact ⟨paid.1,(tape_bounds cert.law cert.allowed cert.fields mem).2.2,paid.2⟩

end CVPRelease.SpineBudget
