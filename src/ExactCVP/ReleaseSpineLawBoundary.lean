import ExactCVP.ReleaseSpineLawCast

/-! # Endpoint cases and the shared empty-child branch -/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open Spine (Frame Follows plan)
open RecPlan (fair)

variable {p n : ℕ} {A : Spec.Basis p n} {v : ℚ}
  {M : Type → Type} [Monad M]

/-- An immediate full stop uses no tape and produces exactly one table. -/
theorem immediate_stop (bits : RecPlan.SupplyBits M) (t : Fin p → ℚ) (b : ℕ)
    (cut : (Projector.step A v n).cut.val = n) :
    let back := (plan (gsLengthSq A) v n).reverse
    back = [Spine.call (gsLengthSq A) 0 v n] ∧
    edges back = [] ∧ joint bits A t b back = pure [terminal] ∧
    finalTable bits A t b back = pure terminal ∧
    RecPlan.build bits n b A t v = pure [fun _ => 0] := by
  have stop := (Projector.step_none_iff A v n).mpr cut
  have eq := SpineRAM.singleton_plan (sq := gsLengthSq A) (s := v) (by
    rw [initial_step, stop])
  dsimp only
  rw [eq, RecPlan.build, RecPlan.grow, stop]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A rank-zero input still has a single row, even though that row
occupies no payload words. This holds also at zero variance. -/
theorem rank_zero (bits : RecPlan.SupplyBits M) (B : Spec.Basis p 0)
    (y : Fin p → ℚ) (q : ℚ) (b : ℕ) :
    let back := (plan (gsLengthSq B) q 0).reverse
    joint bits B y b back = pure [terminal] ∧
    RecPlan.build bits 0 b B y q = pure [fun _ => 0] ∧
    (read 0 terminal).length = 1 ∧ ForestArgs.rowWords (read 0 terminal) = [] ∧
    terminal ≠ [] := by
  have h := immediate_stop bits y b (Projector.step_empty B q 0).1
  exact ⟨h.2.2.1, h.2.2.2.2, rfl, rfl, by decide⟩

/-- With a zero first cut the next call is on the original data, with
the new variance and a positive cut. It emits at full rank. -/
theorem zero_first (t : Fin p → ℚ) (b : ℕ) (hn : 0 < n) (pos : 0 < v)
    (cut : (Projector.step A v n).cut.val = 0) :
    let fs := plan (gsLengthSq A) v n
    let f := Spine.call (gsLengthSq A) 0 v n
    ∃ g gs, fs = f :: g :: gs ∧ Follows f g ∧ g.start = 0 ∧ g.cols = n ∧
      0 < g.variance ∧ 0 < g.cut ∧
      (Projector.step A v n).variance = some g.variance ∧
      joint fair A t b fs.reverse =
        (joint fair A t b (g :: gs).reverse).bind
          (extend (invoke fair n b g.variance (Pick.qSq v n (Projector.step A v n).index)
            ⟨n, A, t⟩)) := by
  intro fs f
  have tr : Spine.Trace (gsLengthSq A) n fs :=
    Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg A) pos
  have result : f.result = Projector.step A v n := initial_step A v
  have finish : f.finish = 0 := by
    rw [Frame.finish, Frame.cut, result, cut]
    rfl
  obtain ⟨rest, he⟩ := List.head?_eq_some_iff.mp (show fs.head? = some f from Spine.head_plan ..)
  rw [he] at tr
  cases rest with
  | nil =>
    cases tr with
    | last ctx stop => exact (hn.ne (finish.symm.trans (ctx.terminal.mp stop))).elim
  | cons g gs =>
    cases tr with
    | more _ edge tail =>
      have cg := tail.context g List.mem_cons_self
      have start := edge.start.trans finish
      refine ⟨g, gs, he, edge, start, by rw [Frame.cols, start, Nat.sub_zero], cg.positive,
        edge.removes, by rw [← result]; exact edge.variance, ?_⟩
      have data : atFrame A t g = ⟨n, A, t⟩ := by rw [atFrame, start, Projector.Problem.cut_zero]
      rw [he, joint_step, kernel_eq fair cg, data, goalSq, result]
      rfl

/-- A child can be empty even if its geometry and all widths are valid. -/
theorem kernel_empty (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ)
    (f g : Frame n) (child : Table) : [] ∈ (kernel fair A t b f g child).support := by
  refine (PMF.mem_support_map_iff ..).mpr ⟨[], ?_, rfl⟩
  simp only [recorded, issue, PMF.monad_map_eq_map]
  refine (PMF.mem_support_map_iff ..).mpr ⟨fun _ => false, TableRows.uniform_mem _, ?_⟩
  exact TableRows.rows_false ..

theorem empty_marks (B : Spec.Basis p n) (t : Fin p → ℚ) (v : ℚ) (l : ℕ)
    (z : Next.Result n) :
    let r := marks B t v l z []
    r.bits = 0 ∧ ∀ x, r.sample x = 0 :=
  ForestArgs.empty_reader B z.cut.val (Nat.le_of_lt_succ z.cut.isLt) t v l z.index
    (depth l z.index + 1)

/-- In particular, all the nonterminal returned tables can simultaneously
be empty. The base table stays present and contains one empty row. -/
theorem empty_history {fs : List (Frame n)} (tr : Spine.Trace (gsLengthSq A) n fs)
    (t : Fin p → ℚ) (b : ℕ) :
    List.replicate fs.tail.length [] ++ [terminal] ∈ (joint fair A t b fs.reverse).support := by
  induction tr with
  | last =>
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  | @more f g gs _ _ _ ih =>
    rw [joint_bind]
    refine (PMF.mem_support_bind_iff ..).mpr ⟨_, ih, ?_⟩
    refine (PMF.mem_support_map_iff ..).mpr ⟨_, kernel_empty A t b f g _, ?_⟩
    rw [List.tail_cons, List.tail_cons, List.length_cons, List.replicate_succ, List.cons_append]

#print axioms immediate_stop
#print axioms rank_zero
#print axioms zero_first
#print axioms kernel_empty
#print axioms empty_marks
#print axioms empty_history

end CVPRelease.SpineLaw
