import ExactCVP.ReleaseTurnWinnerScan

/-!
# Handoff from the ordered grid law to the common transport

The only external segments are the trials including recovery, and any
caller control flow between the final update and the two FINISH copies.
-/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Program State WellFormed)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)
open ScoreFold (Row)
open FlagImage (Local Stage)
open FirstFold (seqP firstMin)
open CVPBase.Distance (squared)
open CVP.Parameters (Schedule)

variable {m n F : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {s : State} {acts : List (PMF (Coeff n))}

/-- The explicit fallback between direct and heated trials is itself
an action, including for an empty list of direct positions. -/
theorem turns_nonempty (B : Basis m n) (t : Fin m → ℚ) (c : Schedule) (us : List (Coeff n))
    (search : Warm.Search n PMF) : GridOrder.turns B t c us search ≠ [] := by
  intro eq
  have len := GridOrder.shape B t c us search
  rw [eq,List.length_nil] at len
  omega

/-- The flat PMF may equivalently be interpreted with the online operation. -/
theorem grid_law (B : Basis m n) (t : Fin m → ℚ) (c : Schedule) (us : List (Coeff n))
    (search : Warm.Search n PMF) :
    GridSolve.walk B t RecPlan.fair c us search =
      (seqP (GridOrder.turns B t c us search)).map (fun ys =>
        (ys.foldl (fun a y => OnlineLimit.improve B t a (some y)) none).getD 0) := by
  rw [GridOrder.order]
  apply congrArg (fun f => PMF.map f _)
  funext ys
  rw [improve_fold,GridOrder.choose_eq]
  rfl

namespace Driver

variable {D : Driver n}

/-- Caller-owned exit routing. It must reach the entry to the real two
copies and keep the frontier, cache, and transport metadata intact. -/
def Route (D : Driver n) (B : Basis m n) (t : Fin m → ℚ) : Prop :=
  ∀ F xs s, D.Ready B t [] F xs s → xs ≠ [] →
    ∃ a, Local D.host s a D.exitFee ∧ a.pc = D.finishPC ∧
      At D.host a.pc (finishCode a.pc) ∧ Recovery F F s.mem a.mem ∧
      a.mem 212 = s.mem 212 ∧ (∀ i, 240 ≤ i → i ≤ 245 → a.mem i = s.mem i) ∧
      (∀ i, 258 ≤ i → i < F → a.mem i = s.mem i)

/-- FINISH may immediately follow the last visit, at zero routing cost. -/
theorem direct_route (site : ∀ F s, D.control [] F s →
    s.pc = D.finishPC ∧ At D.host s.pc (finishCode s.pc)) : D.Route B t := by
  intro F xs s ready _
  obtain ⟨pc,here⟩ := site F s ready.control
  exact ⟨s,raise_credit (stay ready.live) (Nat.zero_le _),pc,here,
    ⟨le_rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def output (D : Driver n) :=
  SearchFork.reached (D.finishPC+2) D.inputLength D.top.size D.change

/-- The observation list comes from the support of the given actions.
Its length proves that FINISH has a resident source. -/
theorem handoff {μ : PMF (Flow.Exit (List (Coeff n)))}
    (route : D.Route B t) (ne : acts ≠ [])
    (collected : Stage D.host s (D.cost m acts) (seqP acts) (D.Collected B t []) μ) :
    ∃ ν, Stage D.host s (D.cost m acts + (D.exitFee + finishFee D.top.size))
      ((seqP acts).map (CleanList.choose B t)) D.output ν := by
  apply collected.next
  intro e he out
  obtain ⟨F,xs,obs,ready⟩ := out
  rw [List.nil_append] at ready
  have support : e.value ∈ (seqP acts).support := by
    rw [← collected.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨e,he,rfl⟩
  have len := seq_length support
  rw [← obs,List.length_map] at len
  have notNil : xs ≠ [] := by
    intro nil
    exact ne (List.length_eq_zero_iff.mp (by rw [← len,nil,List.length_nil]))
  obtain ⟨a,routeRun,pc,site,recov,front,bank,prior⟩ := route F xs e.state ready notNil
  have history : History F D.width B t xs a.mem :=
    ⟨ready.history.recover recov le_rfl,fun h => front.trans (ready.history.frontier h)⟩
  have changeData := ready.table.keep le_rfl bank prior
  obtain ⟨b,ship,next,_,_,_,output⟩ := finish (history.choose notNil) (history.frontier notNil)
    changeData (Nat.size_le_size ready.bound) (routeRun.well ready.well) routeRun.live site
  rw [obs] at output
  exact ⟨b,routeRun.join ship,next.trans (congrArg (· + 2) pc),output⟩

def total (D : Driver n) (m : ℕ) (acts : List (PMF (Coeff n))) :=
  27 + (D.cost m acts + (D.exitFee + finishFee D.top.size))

/-- The caller's initial control predicate can refer to registers unaffected
by the prologue. No assumption about the old cache is required. -/
structure Start (D : Driver n) (acts : List (PMF (Coeff n))) (F : ℕ) (s : State) : Prop where
  live : s.halted = false
  well : WellFormed s
  site : At D.host s.pc (initCode s.pc)
  bound : F ≤ D.top
  table : ChangeAt D.inputLength F D.changeBase D.change s.mem
  control : ∀ b : State, b.pc = s.pc+3 → b.halted = false →
    Initialized s.mem b.mem → D.control acts F b

/-- One charged stage including the initialization, every ordered visit
and the final transfer. The incoming coefficients are not materialized
as a list on RAM. -/
theorem ordered (trials : D.Trials B t) (route : D.Route B t)
    (start : D.Start acts F s) (ne : acts ≠ []) :
    ∃ μ, Stage D.host s (D.total m acts) ((seqP acts).map (CleanList.choose B t)) D.output μ := by
  obtain ⟨a,paid,mv,_,empty⟩ := prologue start.live start.site
  have ready : D.Ready B t acts F [] a :=
    ⟨start.control a paid.next mv.live empty,mv.live,mv.well start.well,
      start.bound,empty.history,empty.change start.table⟩
  obtain ⟨_,all⟩ := collect trials ready
  obtain ⟨_,done⟩ := handoff route ne all
  exact done.before mv

/-- Specialization to the original walk with its shared movement list.
Both the caller's segment and the value marginal are in the same PMF. -/
theorem grid (c : Schedule) (us : List (Coeff n)) (search : Warm.Search n PMF)
    (trials : D.Trials B t) (route : D.Route B t)
    (start : D.Start (GridOrder.turns B t c us search) F s) :
    ∃ μ, Stage D.host s (D.total m (GridOrder.turns B t c us search))
      (GridSolve.walk B t RecPlan.fair c us search)
      (SearchFork.reached (D.finishPC+2) D.inputLength D.top.size D.change) μ := by
  rw [GridOrder.order]
  exact ordered trials route start (turns_nonempty B t c us search)

theorem total_bound (D : Driver n) (m : ℕ) (acts : List (PMF (Coeff n))) :
    D.total m acts ≤ 27 + ((acts.map D.trialFee).sum +
      acts.length * (600*(m+n+D.width+D.signed+(max D.top D.limit).size+2)^4) +
      (D.exitFee + finishFee D.top.size)) := by
  unfold total cost unit
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (fee_polynomial ..)) _) _) _

#print axioms turns_nonempty
#print axioms grid_law
#print axioms direct_route
#print axioms handoff
#print axioms ordered
#print axioms grid
#print axioms total_bound

end Driver
end CVPRelease.TurnWinner
