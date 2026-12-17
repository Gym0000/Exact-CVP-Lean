import ExactCVP.ReleaseMoveOneLink

/-! # Dispatch retaining the visits that certify the full caller frame -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Memory Program State run WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib.Compose
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open NetTape (Plan Call)
open MoveInit (q)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)
open IssuedClip (dispatchPrice dispatchProgram skipTicks askPC)

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {v : State} {x : NetTape.Tape n h}
  {ρ : ℝ} {ν : PMF (Exit (Coeff n))} {τ : Cost} {c : Call m n}

/-- The two local outcomes retain the actual zero-fill execution. -/
def Local (H S : Program) (v : State) (o n : ℕ) (active : Bool)
    (ν : PMF (Exit (Coeff n))) : Prop :=
  ∃ t, IssuedClip.Skipped H S v t o n active ∧
    ν = PMF.pure (Exit.mk (IssuedClip.output n t.mem) t (skipTicks n active))

/-- The issued arm uses the original marked law, including malformed returns. -/
def Called (H S : Program) (v : State) (P b o u h : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (τ : Cost) (c : Call m n) (ν : PMF (Exit (Coeff n))) : Prop :=
  ∃ a μ ξ, run H 1 v = PMF.pure a ∧ a.mem = v.mem ∧
    Issued.Answered H S a b (q P n h) (r P m n h) (p P m n h) e X A h c τ μ ∧
    IssuedClip.Run H S a b (q P n h) (r P m n h) (p P m n h) (z P n h) o u e X A c
      (τ n (IssuedClip.length c)) μ ξ ∧ ν = ξ.map (Exit.after 1)

def Branch (H S : Program) (v : State) (P b o u h : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (τ : Cost) (plan : Plan m n) (ν : PMF (Exit (Coeff n))) : Prop :=
  match plan with
  | .padding => Local H S v o n false ν
  | .rejected => Local H S v o n true ν
  | .ask c => Called H S v P b o u h e X A τ c ν

structure Dispatch (H S : Program) (v : State) (P b o u h : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (τ : Cost) (plan : Plan m n) (ν : PMF (Exit (Coeff n))) : Prop where
  delivered : IssuedClip.Delivered H S v b (q P n h) (p P m n h) o u
    (dispatchPrice S τ A X e h (p P m n h) v.pc o u) A τ plan ν
  branch : Branch H S v P b o u h e X A τ plan ν

/-- Refine the positive arm of dispatch before forgetting the marked exits.
The host pays for one jump and for one issued call at the shifted PC. -/
theorem Ready.ask (w : Ready H S v P b o u e X A x) (hs : Spec.ExactSVP S ρ)
    (full : LinearIndependent ℚ A.col) (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (eq : NetTape.prepare A h x = .ask c) :
    ∃ ν, Dispatch H S v P b o u h e X A (Rect.cost hs) (.ask c) ν := by
  have planned := w.planned
  rw [eq] at planned
  obtain ⟨a,step,pc,alive,mem,clock,here⟩ := IssuedClip.enter_ask planned.2.1 w.live w.site
  have wf := Verdict.run_wellFormed H 1 w.well (t := a) (by rw [step]; simp)
  have ports := w.ports
  have left := w.left
  have clean := w.clean
  rw [← mem] at planned ports left clean
  obtain ⟨μ,ξ,ans,g⟩ := IssuedClip.acceptance hs full eq planned (w.arena.layout h)
    ports.reserved ports.args left pos rep ports.bank ports.matrix clean alive wf here
  let B := dispatchPrice S (Rect.cost hs) A X e h (p P m n h) v.pc o u
  let C := IssuedClip.cost (p P m n h) a.pc S.length u
    (Rect.cost hs n (IssuedClip.length c)) e X c
  have price : 10 + (askPC v.pc).size + C ≤ B := by
    refine le_trans (Nat.add_le_add_left ?_ _) (le_max_right ..)
    have bd := IssuedClip.uniform (u := u) ans eq
    unfold C
    rw [pc] at bd ⊢
    exact bd
  have seg : Segment H v B (ξ.map (Exit.after 1)) :=
    (g.priced.prepend step).weaken (show 1+C ≤ B by omega)
  refine ⟨_,⟨⟨seg,?_,?_⟩,show Called .. from ⟨a,μ,ξ,step,mem,ans,g,rfl⟩⟩⟩
  · rw [PMF.map_comp]
    exact g.answer (τ := Rect.cost hs)
  intro t ht
  have pk := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ v _ w.well
    (seg.physical _ ht)
  obtain ⟨j,hj,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
  obtain ⟨_,_,endPC,live,well,time,_,out,_⟩ := g.exit hj
  change j.state.time ≤ a.time+C at time
  have last : j.state.pc = v.pc + (dispatchProgram v.pc S).length := by
    rw [endPC,pc,← IssuedClip.stop_eq,IssuedClip.program_length]
    rfl
  have elapsed : j.state.time ≤ v.time+B := by omega
  simp only [Exit.after] at pk
  exact ⟨last,live,well,elapsed,by change j.state.peak ≤ v.peak + 2*B; omega,
    (g.result hj).2.1,(g.result hj).2.2.2,mem ▸ out.caller,mem ▸ out.left,mem ▸ out.right,out.clean⟩

theorem Ready.classify (w : Ready H S v P b o u e X A x) (hs : Spec.ExactSVP S ρ)
    (full : LinearIndependent ℚ A.col) (pos : 0 < e) (rep : QueryRAM.Represents X e A) :
    ∃ ν, Dispatch H S v P b o u h e X A (Rect.cost hs) (NetTape.prepare A h x) ν := by
  have planned := w.planned
  have lay := w.arena.layout h
  cases eq : NetTape.prepare A h x with
  | padding =>
    rw [eq] at planned
    obtain ⟨t,f,_,_⟩ := IssuedClip.padding lay.outputHigh planned w.ports.args.cols
      w.ports.reserved.output w.live w.site
    exact ⟨_,f.delivered lay w.well w.clean rfl (le_max_left ..),show Local .. from ⟨t,f,rfl⟩⟩
  | rejected =>
    rw [eq] at planned
    obtain ⟨t,f,_,_⟩ := IssuedClip.rejected lay.outputHigh planned w.ports.args.cols
      w.ports.reserved.output w.live w.site
    exact ⟨_,f.delivered lay w.well w.clean rfl ((IssuedClip.skip_bound ..).trans (le_max_left ..)),
      show Local .. from ⟨t,f,rfl⟩⟩
  | ask c => exact w.ask hs full pos rep eq

end CVPRelease.MoveOne
