import ExactCVP.ReleaseMoveStreamRead

/-! # Exact joint laws for the labels and the actual output memory -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

open GDD.Prob (iidList iidList_zero iidList_succ)
open IssuedClip.Flow (map_on)
variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}
variable {μ : PMF (Exit (List (Label m n h)))} {z : Exit (List (Label m n h))}
  {y : Exit (Label m n h)} {xs : List Unit}


theorem map_iid {α β : Type} (f : α → β) (q : PMF α) (k : ℕ) :
    (iidList q k).map (List.map f) = iidList (q.map f) k := by
  induction k with
  | zero => rw [iidList_zero,iidList_zero,PMF.pure_map]; rfl
  | succ k ih =>
    rw [iidList_succ,iidList_succ,PMF.map_bind,PMF.bind_map,← ih]
    apply congrArg (PMF.bind q)
    funext x
    simp only [Function.comp_def,PMF.map_comp,List.map_cons]

/-- Forget the parser and plan only after applying the actual completion
rule. In particular, a missing reply decodes through the zero fallback. -/
theorem trial_row (S : Program) (τ : Cost) (A : Basis m n) (h u : ℕ) :
    (trial S τ A h u).map row =
      (NetTape.draw A (NetCall.service S τ) h).map (Moves.clip A u) := by
  rw [trial,PMF.map_bind,NetTape.draw,← Draw.fairBits_uniform,PMF.bind_map,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext x
  simp only [Function.comp_apply,PMF.map_comp]
  cases eq : NetTape.prepare A h x with
  | padding | rejected =>
    rw [MoveOne.replies,PMF.pure_map,NetTape.answer_no_query _ rfl,PMF.pure_map]
    rfl
  | ask c =>
    simp only [MoveOne.replies,NetTape.answer,NetTape.Plan.run,NetTape.Plan.query?,
      NetCall.service,PMF.map_comp]
    apply congrArg (PMF.map · (MoveOne.replies S τ (.ask c)))
    funext w
    cases w with
    | none =>
      change Moves.clip A u ((NetTape.Plan.ask c).finish none) =
        Moves.clip A u ((NetTape.Plan.ask c).finish (some 0))
      rw [(NetTape.finish_failure _).1,(NetTape.finish_failure _).2]
    | some => rfl

/-- Every list of labels has its real multiplicity, including duplicate
rows, failed guest calls, pivot rejections and padding. -/
theorem Run.observationLaw (g : Run H S τ A X e P b o h u k s μ) :
    μ.map (fun z => (z.value,tapes A h z.state.mem P k,read z.state.mem n o k)) =
      (iidList (trial S τ A h u) k).map (fun ls => (ls,ls.map Prod.fst,ls.map row)) := by
  rw [← g.joint,PMF.map_comp]
  apply map_on
  intro z hz
  rw [(g.stored hz).rows,(g.stored hz).bits]
  rfl

/-- Equality of the full row-major memory read, with no conditions on
which calls succeeded and no exchange of the clamped decoder. -/
theorem Run.readLaw (g : Run H S τ A X e P b o h u k s μ) :
    μ.map (fun z => read z.state.mem n o k) =
      iidList ((NetTape.draw A (NetCall.service S τ) h).map (Moves.clip A u)) k := by
  rw [← trial_row,← map_iid,← g.joint,PMF.map_comp]
  exact map_on fun z hz => (g.stored hz).rows

theorem Run.sample (g : Run H S τ A X e P b o h u k s μ) {d confidence : ℕ}
    (height : h = Moves.height A u) (count : k = Moves.repetitions h d confidence) :
    μ.map (fun z => read z.state.mem n o k) =
      RobustNet.sample A (NetCall.service S τ) u d confidence := by
  rw [g.readLaw,← map_iid,RobustNet.sample_eq]
  rw [← RobustNet.draw_eq_program,← height,← count]
  rfl

theorem Run.moving (g : Run H S τ A X e P b o h u k s μ)
    {c : CVP.Parameters.Schedule} {confidence : ℕ}
    (grid : u = Moves.gridExponent A) (height : h = Moves.height A u)
    (count : k = Moves.repetitions h (CVP.Parameters.hot c n) confidence) :
    μ.map (fun z => read z.state.mem n o k) =
      ForestInput.moving A RecPlan.fair (NetCall.service S τ) c confidence := by
  rw [ForestInput.moving_law,g.sample height count,grid]

theorem Run.prefix (g : Run H S τ A X e P b o h u k s μ)
    {c : CVP.Parameters.Schedule} {confidence d : ℕ}
    (grid : u = Moves.gridExponent A) (height : h = Moves.height A u)
    (count : k = Moves.repetitions h (CVP.Parameters.hot c n) confidence)
    (hd : d ≤ CVP.Parameters.hot c n) :
    μ.map (fun z => ForestInput.prefixOf A d confidence (read z.state.mem n o k)) =
      RobustNet.sample A (NetCall.service S τ) (Moves.gridExponent A) d confidence := by
  rw [← ForestInput.prefix_law A (NetCall.service S τ) hd confidence,
    ← grid,← g.sample height count,PMF.map_comp]
  rfl

theorem repetitions_pos (h d confidence : ℕ) : 0 < Moves.repetitions h d confidence := by
  rw [Moves.repetitions,Moves.blockSize]
  change 0 < 9437184 * (h+17) * (2^Moves.bits h * 2^Moves.bits h) * 2^(132*d+1) *
    (h+confidence+2)
  positivity

end CVPRelease.MoveStream
