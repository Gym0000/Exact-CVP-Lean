import ExactCVP.ReleaseHotChoice
import ExactCVP.ReleaseRoundStack

/-! # One tag, two physical lists and the placed search on a single stopped run -/
namespace CVPRelease.HotPair
open LinftySVP.Algorithm (State Memory Program)
open CVP.Parameters (Schedule Fits)
open Spec (Basis Coeff)
open SpineLaw (Rows)
open HotSetup (finish shift)
open ListHeaders (Call Scalars)
open TapeRAM (Tape)
open HotFrames (Pair free Done total wordBound)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n p f b K limit width work : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {w : Tape n} {x z u : State} {c : Call} {us : Rows n} {P Z : Program}
    {σ : Schedule} {T : ℕ → ℕ} {ρ δ : ℝ}

def program (σ : Schedule) (Z : Program) (pc : ℕ) :=
  HotSetup.code pc ++ searchCode σ Z (pc+820)

theorem length (σ : Schedule) (Z : Program) (pc : ℕ) :
    (program σ Z pc).length = 28869 + 32*Z.length := by
  rw [program,List.length_append,HotSetup.code_length,search_length];omega

structure Begin (B : Basis m n) (t : Fin m → ℚ) (p : ℕ) (us : Rows n)
    (c : Call) (x : State) : Prop where
  entry : HotSetup.Entry p c.F B t x.mem
  rows : HotSetup.Rows p c.F m us x.mem
  fields : Scalars c x.mem
  score : Scoring B t c.F x.mem
  positive : 0 < n
  full : LinearIndependent ℚ B.col
  split : 15*c.split ≤ n
  count : us.length = c.K
  reps : x.mem 126 = (ForestInput.count n 4:ℤ)
  live : x.halted = false

theorem Begin.setup (h : Begin B t p us c x)
    (r : HotSetup.Ready true x p c.F b B t w z) :
    Setup B t w p c.F b us c x z ∧ Scoring B t (finish c.F m n) z.mem := by
  have fields := h.fields
  have keep := r.kept.bank
  refine ⟨⟨r,h.rows,?_,h.positive,h.full,h.split,h.count⟩,?_⟩
  · refine ⟨r.result.ports.free,?_,?_,?_,?_,?_,?_,?_,fields.positive,r.kept.clean⟩
    all_goals rw [keep _ (by decide) (by decide)]
    exacts [fields.count,fields.split,fields.exponent,fields.x,fields.y,fields.b,fields.q]
  · exact h.score.keep (by rw [HotSetup.finish_add];exact Nat.le_add_right ..)
      (r.kept.score _ (by decide) (by decide)) (r.kept.score _ (by decide) (by decide))
      fun i lo hi => r.kept.old _ (by omega) hi

noncomputable def runLaw (B : Basis m n) (t : Fin m → ℚ) (x : State) (σ : Schedule)
    (Z : Program) (T : ℕ → ℕ) (c : Call) :=
  GridArgs.hotTrial B t RecPlan.fair x.mem (GridSolve.search B t σ Z T)
    ((c.b:ℚ)/c.q) ((c.x:ℚ)/c.y)

theorem Begin.equation (h : Begin B t p us c x) (σ : Schedule) (Z : Program) (T : ℕ → ℕ) :
    (Draw.fairBits n).bind (fun w => chosen σ B t Z T w c us) =
      runLaw B t x σ Z T c := by
  have hy : Draw.fairBits n = RecPlan.fair n := by rw [Draw.fairBits_uniform];rfl
  rw [hy,runLaw,GridArgs.hotTrial]
  apply congrArg
  funext tag
  rw [expand]
  simp only [GridArgs.hotCall,h.fields.split,h.fields.exponent,h.reps,
    Int.toNat_natCast,h.rows.hot]
  rfl

def Fees (P Z : Program) (σ : Schedule) (K : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (p : ℕ) (c : Call) (us : Rows n) (x : State) (work limit width : ℕ) : Prop :=
  ∀ (w : Tape n) (z : State), HotSetup.Ready true x p c.F (Spec.cvpBits B t).length B t w z →
    ∃ time space search, Budget P B t w p c.F c us z.pc time space ∧
      SearchFee P Z σ K B t w c us z c.F space search limit width ∧
      price m n c.F time space search z ≤ work

theorem output (r : HotSetup.Ready true x p c.F b B t w z)
    {v : Coeff n} (ret : Result (finish c.F m n) limit width Z z v u) (σ : Schedule) :
    RoundStack.Output (program σ Z) x c.F limit width v u := by
  have le : c.F ≤ finish c.F m n := by rw [HotSetup.finish_add];exact Nat.le_add_right ..
  have pc : z.pc = x.pc+820 := r.pc
  refine ⟨⟨ret.prior.anchor.trans r.kept.marker,fun i lo hi =>
    (ret.prior.prior _ lo (hi.trans_le le)).trans (r.kept.old i (by omega) hi)⟩,
    ret.live,by rw [ret.pc,pc,length];omega,_,_,ret.pointer,ret.cursor,le.trans ret.low,
    ret.high,ret.clean,ret.row⟩

theorem trial (fit : Fits σ ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (h : Begin B t p us c x) (fee : Fees P Z σ K B t p c us x work limit width)
    (site : Guest.Placed P x.pc (program σ Z x.pc)) :
    ∃ μ, Stage P x (HotSetup.price true c.F m n (Spec.cvpBits B t).length x.pc+work)
      (runLaw B t x σ Z T c) (RoundStack.Output (program σ Z) x c.F limit width) μ := by
  unfold program at site
  obtain ⟨ν,_,init⟩ := HotSetup.cached_stage h.entry h.full h.live (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [HotSetup.code_length] at tail
  rw [← h.equation]
  refine init.follow _ ?_
  intro e _ r
  obtain ⟨data,score⟩ := h.setup r
  obtain ⟨time,space,search,budget,endFee,le⟩ := fee _ _ r
  have pc : e.state.pc = x.pc+820 := r.pc
  have put : Guest.Placed P e.state.pc (searchCode σ Z e.state.pc) := by rw [pc];exact tail
  obtain ⟨μ,body⟩ := choose fit calls rate data score budget endFee put
  refine ⟨μ,body.segment.weaken le,body.law,?_⟩
  intro a ha
  obtain ⟨out,paid⟩ := body.post a ha
  exact ⟨output r out σ,paid.trans (Nat.add_le_add_left le _)⟩

#print axioms program
#print axioms length
#print axioms Begin.setup
#print axioms Begin.equation
#print axioms trial
end CVPRelease.HotPair
