import ExactCVP.ReleaseVisitPrice
import ExactCVP.ReleaseTraverse

/-!
# A charged rectangular search, down to the final six instructions

The loop may change the allocation frontier on every call. Its proof labels
retain all outcomes, while memory only maintains the first best candidate.
In particular a complete sequence of failed oracle searches remains an
ordinary terminating path and must actually write the three zero indices.
-/
noncomputable section
namespace CVPRelease.Rectangle
open LinftySVP.Algorithm (Program State WellFormed)
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open Adaptive (Charge)
open Incumbent (Cached)

variable {a b c d N pc : ℕ} {J : Split.IntInput a b c d} {pos : 0 < N}
    {H Z : Program} {T : ℕ → ℕ} {s : State} {cap : Charge}

abbrev Idx (a b c N : ℕ) := Split.BlockId a b c N
abbrev Reply (a b c : ℕ) := Option (TripleIndex a b c)
abbrev Inv (a b c N : ℕ) := List (Idx a b c N) → State → Prop

def updates (J : Split.IntInput a b c d) (s : State) (v : Exit (Reply a b c)) : Prop :=
  ∀ q, Cached J q s.mem → Cached J (Split.prefer J.cost q v.value) v.state.mem

def driver (H Z : Program) (T : ℕ → ℕ) (J : Split.IntInput a b c d) (pos : 0 < N)
    (cap : Charge) (ready : Inv a b c N) : Traverse.Body (Idx a b c N) (Reply a b c) where
  host := H
  cost := cap
  law := (J.search pos).trial Z T
  ready := ready
  returned _ := updates J

variable {ready : Inv a b c N} {xs : List (Idx a b c N)} {z : Exit (List (Reply a b c))}

theorem fold (path : Traverse.Path (driver H Z T J pos cap ready) xs s z)
    (q : Reply a b c) (old : Cached J q s.mem) :
    Cached J (z.value.foldl (Split.prefer J.cost) q) z.state.mem := by
  induction path generalizing q with
  | nil => exact old
  | cons head _ ih => exact ih _ (head.post q old)

theorem record (path : Traverse.Path (driver H Z T J pos cap ready) xs s z)
    (old : Cached J none s.mem) : Cached J (Split.best J.cost z.value) z.state.mem := by
  rw [← Incumbent.foldl_best]
  exact fold path none old

theorem schedule_law (J : Split.IntInput a b c d) (pos : 0 < N) (Z : Program) (T : ℕ → ℕ) :
    (Split.schedule a b c N).mapM ((J.search pos).trial Z T) = (J.search pos).outcomes Z T := by
  unfold Split.Search.outcomes
  induction Split.schedule a b c N with
  | nil => rw [List.mapM_nil, Split.drawAll]; rfl
  | cons i is ih => rw [List.mapM_cons, ih, Split.drawAll]; rfl

structure Last (J : Split.IntInput a b c d) (pc : ℕ) (x : Exit (List (Reply a b c)))
    (t : State) : Prop where
  next : t.pc = pc + 6
  live : t.halted = false
  result : Incumbent.Extracted J (Split.best J.cost x.value) t.mem

structure End (H Z : Program) (T : ℕ → ℕ) (J : Split.IntInput a b c d) (pos : 0 < N)
    (cap : Charge) (ready : Inv a b c N) (pc : ℕ) (s : State)
    (y : Exit (TripleIndex a b c)) : Prop where
  traced : ∃ x fee, Traverse.Path (driver H Z T J pos cap ready) (Split.schedule a b c N) s x ∧
    ready [] x.state ∧ Adaptive.Move H Incumbent.extractWrites (Incumbent.finishBudget pc)
      x.state y.state fee ∧ Last J pc x y.state ∧
    y.ticks = x.ticks + fee.ticks ∧ y.value = (J.search pos).choose x.value
  stored : Incumbent.TripleAt y.value y.state.mem
  time : y.state.time ≤ s.time + ((Split.schedule a b c N).length * cap.time +
    (Incumbent.finishBudget pc).time)

/-- The history in the conclusion is proof data. The actual hardware never
needs to store all replies or to consult a schedule supplied by a caller. -/
theorem finish (step : Traverse.Step (driver H Z T J pos cap ready))
    (initial : ready (Split.schedule a b c N) s) (empty : Cached J none s.mem)
    (last : ∀ t, ready [] t → t.pc = pc ∧ t.halted = false)
    (site : Guest.Placed H pc (Incumbent.extractCode pc)) :
    ∃ μ : PMF (Exit (TripleIndex a b c)),
      Segment H s ((Split.schedule a b c N).length * cap.ticks + 6) μ ∧
      μ.map Exit.value = (J.search pos).law Z T ∧
      ∀ y ∈ μ.support, End H Z T J pos cap ready pc s y := by
  obtain ⟨μ,walk⟩ := Traverse.walk step initial
  have exec (x) (hx : x ∈ μ.support) :
      ∃ t fee, Adaptive.Move H Incumbent.extractWrites (Incumbent.finishBudget pc)
        x.state t fee ∧ Last J pc x t := by
    have path := walk.valid x hx
    obtain ⟨atPC,live⟩ := last _ (path.at_end initial)
    have here : Guest.Placed H x.state.pc (Incumbent.extractCode x.state.pc) := by
      rw [atPC]; exact site
    obtain ⟨t,ret,mv,_,out⟩ := Incumbent.finish_placed (record path empty) live here
    rw [atPC] at mv
    exact ⟨t,_,mv,by rw [ret.pc,atPC],ret.live,out⟩
  obtain ⟨ν,run,law,valid⟩ := Flow.postprocess walk.segment (J.search pos).choose
    (fun x t _ => Last J pc x t) exec
  have dist : μ.map Exit.value = (J.search pos).outcomes Z T :=
    walk.law.trans (schedule_law J pos Z T)
  rw [dist] at law
  refine ⟨ν,run,law,?_⟩
  intro y hy
  obtain ⟨x,hx,fee,mv,res,ticks,val⟩ := valid y hy
  have path := walk.valid x hx
  refine ⟨⟨x,fee,path,path.at_end initial,mv,res,ticks,val⟩,?_,?_⟩
  · rw [val]
    exact res.result.triple
  · rw [mv.path.time]
    exact (Nat.add_le_add path.bound.2.2 mv.bound.2).trans_eq (Nat.add_assoc ..)

#print axioms finish
end CVPRelease.Rectangle
