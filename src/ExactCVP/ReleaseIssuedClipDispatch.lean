import ExactCVP.ReleaseIssuedClipBranch

/-! # A single placed image and continuation for all three planner outcomes -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Program State WellFormed bits run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.Flow (Exit Segment)
open Spec (Coeff Basis)
open MatVec (Mat)
open NetTape (Plan Call)

variable {m n p b q r z o height u B : ℕ} {A : Basis m n} {c : Call m n}
  {tape : NetTape.Tape n height} {e : ℤ} {X : Mat m n} {H S : Program}
  {s v : State} {τ : CVP.Parameters.Cost} {ρ : ℝ} {active : Bool} {plan : Plan m n}

def nextBank (p : ℕ) : Plan m n → ℕ
  | .ask c => Issued.frontier p (length c)
  | .padding | .rejected => p

/-- The local price covers the longer padding path. The other term pays
the positive branch and the issued allowance at the relocated entry. -/
noncomputable def dispatchPrice (S : Program) (τ : CVP.Parameters.Cost) (A : Basis m n)
    (X : Mat m n) (e : ℤ) (height p pc o u : ℕ) :=
  max (skipPrice pc S.length o n false)
    (10 + (askPC pc).size + allowance S τ A X e height p (askPC pc) u)

/-- The result buffer and common continuation PC agree on every arm.
The local branches leave the entire unused guest bank alone. -/
structure Delivered (H S : Program) (s : State) (b q p o u B : ℕ) (A : Basis m n)
    (τ : CVP.Parameters.Cost) (plan : Plan m n) (ν : PMF (Exit (Coeff n))) : Prop where
  physical : Segment H s B ν
  law : ν.map (fun v => output n v.state.mem) =
    (NetTape.answer (NetCall.service S τ) plan).map (Moves.clip A u)
  valid : ∀ v ∈ ν.support,
    v.state.pc = s.pc + (dispatchProgram s.pc S).length ∧ v.state.halted = false ∧
    WellFormed v.state ∧ v.state.time ≤ s.time + B ∧ v.state.peak ≤ s.peak + 2*B ∧
    v.value = output n v.state.mem ∧ Edge.RowAt v.state.mem o v.value ∧
    (∀ j, 240 ≤ j → j < 256 → v.state.mem j = s.mem j) ∧
    (∀ j ∈ rg b (m*n), v.state.mem j = s.mem j) ∧
    (∀ j ∈ rg q (n*n), v.state.mem j = s.mem j) ∧
    Guest.Clean (nextBank p plan) v.state.mem

theorem skip_bound (active : Bool) (pc sz o n : ℕ) :
    skipPrice pc sz o n active ≤ skipPrice pc sz o n false := by
  unfold skipPrice QueryRAM.charge
  gcongr
  cases active <;> simp [localTicks]

theorem Skipped.delivered (h : Skipped H S s v o n active)
    (lay : Layout b q r p z o m n) (well : WellFormed s) (clean : Guest.Clean p s.mem)
    (no : plan.query? = none) (le : skipPrice s.pc S.length o n active ≤ B) :
    Delivered H S s b q p o u B A τ plan
      (PMF.pure (Exit.mk (output n v.mem) v (skipTicks n active))) := by
  refine ⟨h.segment.weaken le,?_,?_⟩
  · rw [NetTape.answer_no_query _ no,PMF.pure_map,PMF.pure_map]
    exact congrArg PMF.pure (h.result.value.trans (clip_zero A u).symm)
  intro x hx
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
  have hv : v ∈ (run H (skipTicks n active) s).support := by rw [h.law]; simp
  have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s v well hv
  have time := h.time.trans (Nat.add_le_add_left le _)
  have lo := lay.outputHigh
  have hi := lay.outputEnd
  have lower := lay.toLayout.high
  have F : nextBank p plan = p := by cases plan <;> first | rfl | contradiction
  refine ⟨h.pc,h.live,Verdict.run_wellFormed H _ well hv,time,
    by change v.peak ≤ _; omega,rfl,?_,?_,?_,?_,?_⟩
  · change Edge.RowAt v.mem o (output n v.mem)
    rw [h.result.value]
    exact h.result.zeros
  · exact fun j _ _ => h.frame j (by rw [mem_local]; omega)
  · intro j hj
    have sep := Finset.disjoint_left.mp lay.leftOutput hj
    have := lay.leftHigh
    rw [mem_rg] at hj sep
    exact h.frame _ (by rw [mem_local]; omega)
  · intro j hj
    have sep := Finset.disjoint_left.mp lay.rightOutput hj
    have := lay.rightHigh
    rw [mem_rg] at hj sep
    exact h.frame _ (by rw [mem_local]; omega)
  · rw [F]
    exact fun j high => (h.frame _ (by rw [mem_local]; omega)).trans (clean j high)

/-- The positive branch consumes exactly the one test instruction before
the issued entry. Its charge includes the target address in the caller. -/
theorem enter_ask (on : s.mem 227 = 1) (live : s.halted = false)
    (site : At H s.pc (dispatchProgram s.pc S)) :
    ∃ x, run H 1 s = PMF.pure x ∧ x.pc = askPC s.pc ∧ x.halted = false ∧ x.mem = s.mem ∧
      x.time = s.time + (10 + (askPC s.pc).size) ∧ At H x.pc (program x.pc S) := by
  obtain ⟨first,_,_,last⟩ := parts site
  obtain ⟨x,enter,pc,alive,mem,clock,_⟩ := (jump (by decide) first s.mem).exec s rfl rfl live
  rw [on,ite_eq_left (by decide)] at pc
  rw [on,show bits (1 : ℤ) = 1 from rfl] at clock
  exact ⟨x,enter,pc,alive,mem,by omega,by rw [pc]; exact last⟩

theorem dispatch_ask (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (ask : NetTape.prepare A height tape = .ask c)
    (planned : MovePlan.Output A q s.mem (.ask c))
    (lay : Layout b q r p z o m n) (reserve : Reserved m b z u o e s.mem)
    (args : QueryRAM.Args b q r m n e s.mem) (left : Edge.TableAt s.mem b X)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (base : s.mem 204 = (p : ℤ)) (matrix : s.mem 226 = (q : ℤ)) (clean : Guest.Clean p s.mem)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (dispatchProgram s.pc S)) :
    ∃ ν, Delivered H S s b q p o u (dispatchPrice S (Rect.cost hs) A X e height p s.pc o u)
      A (Rect.cost hs) (.ask c) ν := by
  obtain ⟨x,enter,pc,alive,mem,time,here⟩ := enter_ask planned.2.1 live site
  have wf := Verdict.run_wellFormed H 1 well (t := x) (by rw [enter]; simp)
  rw [← mem] at planned reserve args left base matrix clean
  obtain ⟨_,ν,ans,h⟩ := acceptance hs full ask planned lay reserve args left pos rep
    base matrix clean alive wf here
  let B := dispatchPrice S (Rect.cost hs) A X e height p s.pc o u
  let C := cost p x.pc S.length u (Rect.cost hs n (length c)) e X c
  have allow : 10 + (askPC s.pc).size + C ≤ B := by
    apply le_trans _ (le_max_right ..)
    exact Nat.add_le_add_left (show C ≤ _ by
      have le := uniform (u := u) ans ask
      rw [pc] at le
      unfold C
      rw [pc]
      exact le) _
  have seg : Segment H s B (ν.map (Exit.after 1)) :=
    (h.priced.prepend enter).weaken (show 1 + C ≤ B by omega)
  refine ⟨_,seg,?_,?_⟩
  · rw [PMF.map_comp]
    exact h.answer (τ := Rect.cost hs)
  intro v hv
  have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s _ well
    (seg.physical _ hv)
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  obtain ⟨_,_,next,running,wellV,elapsed,_,out,_⟩ := h.exit ha
  have t : a.state.time ≤ s.time + B := by
    change a.state.time ≤ x.time + C at elapsed
    omega
  have last : a.state.pc = s.pc + (dispatchProgram s.pc S).length := by
    rw [next,pc,← stop_eq,program_length]
    rfl
  simp only [Exit.after] at peak
  exact ⟨last,running,wellV,t,by change a.state.peak ≤ s.peak + 2*B; omega,
    (h.result ha).2.1,(h.result ha).2.2.2,mem ▸ out.caller,mem ▸ out.left,mem ▸ out.right,out.clean⟩

/-- One fixed surrounding text, with separate paths and a common price
for every prepared tape. No clock, tape or plan is embedded in the code. -/
theorem dispatch (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (planned : MovePlan.Output A q s.mem (NetTape.prepare A height tape))
    (lay : Layout b q r p z o m n) (reserve : Reserved m b z u o e s.mem)
    (args : QueryRAM.Args b q r m n e s.mem) (left : Edge.TableAt s.mem b X)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (base : s.mem 204 = (p : ℤ)) (matrix : s.mem 226 = (q : ℤ)) (clean : Guest.Clean p s.mem)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (dispatchProgram s.pc S)) :
    ∃ ν, Delivered H S s b q p o u (dispatchPrice S (Rect.cost hs) A X e height p s.pc o u)
      A (Rect.cost hs) (NetTape.prepare A height tape) ν := by
  cases planEq : NetTape.prepare A height tape with
  | padding =>
    rw [planEq] at planned
    obtain ⟨_,h,_,_⟩ := padding lay.outputHigh planned args.cols reserve.output live site
    exact ⟨_,h.delivered lay well clean rfl (le_max_left ..)⟩
  | rejected =>
    rw [planEq] at planned
    obtain ⟨_,h,_,_⟩ := rejected lay.outputHigh planned args.cols reserve.output live site
    exact ⟨_,h.delivered lay well clean rfl ((skip_bound ..).trans (le_max_left ..))⟩
  | ask c =>
    rw [planEq] at planned
    exact dispatch_ask hs full planEq planned lay reserve args left pos rep base matrix clean
      live well site

end CVPRelease.IssuedClip
