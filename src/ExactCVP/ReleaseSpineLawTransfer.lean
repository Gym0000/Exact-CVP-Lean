import ExactCVP.ReleaseSpineLawTables

/-!
# Composition with a stateful child step

The observable table is allowed to live in an arbitrary state. The log is
proof data. It is never supplied to a transition. Matching the distribution
of each full table, on reachable states only, suffices for the entire log.
-/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open Spine (Frame Follows Context)
open RecPlan (fair)

open LinftySVP.Algorithm.Structured (bind_congr_support)

variable {p n b : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ}
  {fs : List (Frame n)} {xs : Fin n → ℚ}
  {S : Type} {M : Type → Type} [Monad M]

/-- Record the old live table at the moment the step starts. -/
def logStep (view : S → Table) (next : Step M n S) : Step M n (S × History) :=
  fun f g x => (fun y => (y, view x.1 :: x.2)) <$> next f g x.1

def logged (view : S → Table) (next : Step M n S) (init : M S)
    (back : List (Frame n)) : M (S × History) :=
  sweep (logStep view next) ((fun x => (x, [])) <$> init) back

def observe (view : S → Table) (x : S × History) : History := view x.1 :: x.2

theorem logged_bind (view : S → Table) (next : Step PMF n S) (init : PMF S)
    (f g : Frame n) (gs : List (Frame n)) :
    logged view next init (f :: g :: gs).reverse =
      (logged view next init (g :: gs).reverse).bind (logStep view next f g) :=
  sweep_step _ _ _ _ _

/-- The extra observations have no effect on the state law. -/
theorem logged_fst (tr : Spine.Trace xs n fs) (view : S → Table)
    (next : Step PMF n S) (init : PMF S) :
    (logged view next init fs.reverse).map Prod.fst = sweep next init fs.reverse := by
  induction tr with
  | last =>
    change (init.map (fun x => (x, ([] : History)))).map Prod.fst = init
    rw [PMF.map_comp]
    exact PMF.map_id _
  | @more f g gs _ _ _ ih =>
    rw [logged_bind, sweep_step, ← ih, PMF.map_bind]
    change _ = PMF.bind (PMF.map Prod.fst _) (next f g)
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext x
    rw [logStep, PMF.monad_map_eq_map, PMF.map_comp]
    exact PMF.map_id _

/-- The only comparisons required of a stateful implementation. The
premise supplies the actual adjacent pair, the entire later suffix, and
reachability in the original state computation without logging. -/
def Matches (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ) (fs : List (Frame n))
    (view : S → Table) (next : Step PMF n S) (init : PMF S) : Prop :=
  ∀ (pre : List (Frame n)) (f g : Frame n) (gs : List (Frame n)),
    fs = pre ++ f :: g :: gs → Context (gsLengthSq A) n f → Follows f g →
    Spine.Trace (gsLengthSq A) n (g :: gs) →
    ∀ s ∈ (sweep next init (g :: gs).reverse).support, Width g.remaining (view s) →
      (next f g s).map view = kernel fair A t b f g (view s)

variable {view : S → Table} {next : Step PMF n S} {init : PMF S}

theorem Matches.tail {f : Frame n} (h : Matches A t b (f :: fs) view next init) :
    Matches A t b fs view next init := by
  intro pre a g gs split
  exact h (f :: pre) a g gs (congrArg (f :: ·) split)

/-- Induction on actual conditional PMFs. The state may contain arbitrary
other data correlated with the child. No assumption about joint access to
two different entries or two different frames is needed. -/
theorem transfer_joint (tr : Spine.Trace (gsLengthSq A) n fs)
    (start : init.map view = PMF.pure terminal)
    (localLaw : Matches A t b fs view next init) :
    (logged view next init fs.reverse).map (observe view) = joint fair A t b fs.reverse := by
  induction tr with
  | last =>
    change (init.map (fun x => (x, ([] : History)))).map (observe view) = PMF.pure [terminal]
    rw [PMF.map_comp]
    have h := congrArg (PMF.map (fun t => [t])) start
    rw [PMF.map_comp, PMF.pure_map] at h
    exact h
  | @more f g gs ctx edge rest ih =>
    have tail := ih localLaw.tail
    rw [logged_bind, PMF.map_bind, joint_bind, ← tail, PMF.bind_map]
    apply bind_congr_support
    intro x hx
    have reach : x.1 ∈ (sweep next init (g :: gs).reverse).support := by
      rw [← logged_fst rest view]
      exact (PMF.mem_support_map_iff ..).mpr ⟨x, hx, rfl⟩
    have hist : observe view x ∈ (joint fair A t b (g :: gs).reverse).support := by
      rw [← tail]
      exact (PMF.mem_support_map_iff ..).mpr ⟨x, hx, rfl⟩
    have shape := (joint_shape rest hist).1
    have width : Width g.remaining (view x.1) :=
      shape.get (i := 0) (Nat.succ_pos _) (Nat.succ_pos _)
    have eq := localLaw [] f g gs rfl ctx edge rest x.1 reach width
    rw [logStep, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_apply]
    change _ = (kernel fair A t b f g (view x.1)).map (fun ys => ys :: observe view x)
    rw [← eq, PMF.map_comp]
    rfl

/-- In particular an implementation that overwrites its live table can
discard the entire log. -/
theorem transfer_final (tr : Spine.Trace (gsLengthSq A) n fs)
    (start : init.map view = PMF.pure terminal)
    (localLaw : Matches A t b fs view next init) :
    (sweep next init fs.reverse).map view = finalTable fair A t b fs.reverse := by
  rw [← logged_fst tr view, ← top_joint, ← transfer_joint tr start localLaw,
    PMF.map_comp, PMF.map_comp]
  rfl

/-- It is enough to verify the one-step law with typed rows. A real reader
may use the exact recorded cut and index via `recorded_eq` and `header_eq`. -/
theorem matches_of_typed
    (step : ∀ (pre : List (Frame n)) (f g : Frame n) (gs : List (Frame n)),
      fs = pre ++ f :: g :: gs → Context (gsLengthSq A) n f → Follows f g →
      Spine.Trace (gsLengthSq A) n (g :: gs) →
      ∀ s ∈ (sweep next init (g :: gs).reverse).support,
      ∀ child : Rows g.remaining, view s = erase child →
        (next f g s).map view = (recorded fair A t b f g (erase child)).map erase) :
    Matches A t b fs view next init := by
  intro pre f g gs split ctx edge rest s reach width
  have law := step pre f g gs split ctx edge rest s reach (read g.remaining (view s))
    (erase_read width).symm
  rw [erase_read width] at law
  exact law

#print axioms logStep
#print axioms logged
#print axioms observe
#print axioms logged_bind
#print axioms Matches
#print axioms Matches.tail
#print axioms logged_fst
#print axioms transfer_joint
#print axioms transfer_final
#print axioms matches_of_typed

end CVPRelease.SpineLaw
