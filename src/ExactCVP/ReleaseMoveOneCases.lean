import ExactCVP.ReleaseMoveOneLaw

/-! # Physical branch and failure witnesses for the whole draw -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Program State run)
open RSA.RAM.Lib.Compose
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open NetTape (Plan Call)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Cost)
open CVP.FixedMoves (point)

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s v : State} {c : Call m n}
  {ν : PMF (Exit (Coeff n))} {τ : Cost} {j : Exit (Coeff n)}

/-- In the positive branch the reply is read from the same supported guest.
No promise is made that the guest produced a shortest vector. -/
structure Asked (S : Program) (P o h u : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (τ : Cost) (c : Call m n) (j : Exit (Coeff n)) : Prop where
  positive : 0 < n
  legal : LinearIndependent ℚ c.query.col
  query : c.query = Rect.computeQuery A c.change
  change : Edge.TableAt j.state.mem (MoveInit.q P n h) c.change
  factor : j.state.mem 16 = c.multiplier
  wire : QueryRAM.Encoded (r P m n h) (p P m n h) (QueryRAM.inputBits e X c.change)
    c.query j.state.mem
  guest : ∃ t ∈ (Rect.states S τ c.query).support,
    t.halted = true ∧ Issued.read n j.state.mem =
      Decode.reply n (ShortBits.cap (IssuedClip.length c)) t.mem
  answer : j.value = Moves.clip A u ((Plan.ask c).finish (Issued.read n j.state.mem))
  malformed : Issued.read n j.state.mem = none →
    j.state.mem 2 = 0 ∧ j.state.mem 216 = 0 ∧ j.value = 0 ∧
    Edge.RowAt j.state.mem o (0 : Coeff n)

theorem Called.result (called : Called H S v P b o u h e X A τ c ν) (hj : j ∈ ν.support) :
    Asked S P o h u e X A τ c j := by
  obtain ⟨a,μ,ξ,_,_,ans,f,rfl⟩ := called
  obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hj
  obtain ⟨w,hw,visit⟩ := f.visit ht
  obtain ⟨out,_,ansEq,_⟩ := f.result ht
  have observed := (f.reply_eq hw visit).trans
    ((f.issued.read_eq hw).trans (f.issued.observed hw).1)
  have guest : w.value.guest ∈ (Rect.states S τ c.query).support := by
    unfold Rect.states
    rw [← ans.execution.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨w,hw,rfl⟩
  refine ⟨ans.pos,ans.full,ans.query,out.change,out.multiplier,f.encoded (v := t) ht,
    ⟨_,guest,(ans.guest w hw).1,observed⟩,ansEq,?_⟩
  intro bad
  obtain ⟨off,flag,zero,row,_⟩ := f.malformed hw visit (observed.symm.trans bad)
  exact ⟨off,flag,zero,row⟩

/-- Padding and pivot rejection are different local paths. Their final
status tags differ even at rank zero, where no output words are written. -/
def Classified (S : Program) (P o h u : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (τ : Cost) (j : Exit (Coeff n)) : Plan m n → Prop
  | .padding => j.state.mem 216 = 0 ∧ j.state.mem 2 = 0 ∧ Issued.read n j.state.mem = none ∧ j.value = 0
  | .rejected => j.state.mem 216 = 1 ∧ j.state.mem 2 = 0 ∧ Issued.read n j.state.mem = none ∧ j.value = 0
  | .ask c => Asked S P o h u e X A τ c j

namespace Run

variable (g : Run H S s P b o u h e X A τ ν)
include g

theorem classified (hj : j ∈ ν.support) :
    Classified S P o h u e X A τ j (request P h A j.state) := by
  obtain ⟨y,v,ξ,t,f,d,ht,rfl⟩ := g.path hj
  have obs : sample P n h t.state = y.value := f.observe d ht
  have branch := d.branch
  change Classified _ _ _ _ _ _ _ _ _ _ (request P h A t.state)
  rw [request,obs]
  cases eq : NetTape.prepare A h y.value with
  | padding | rejected =>
    rw [eq] at branch
    obtain ⟨sk,_,zero,off⟩ := Local.result branch ht
    exact ⟨sk.result.tag,sk.result.flag,off,zero⟩
  | ask c =>
    rw [eq] at branch
    have result := Called.result branch ht
    exact ⟨result.positive,result.legal,result.query,result.change,result.factor,result.wire,
      result.guest,result.answer,result.malformed⟩

theorem asked (hj : j ∈ ν.support) (eq : request P h A j.state = .ask c) :
    Asked S P o h u e X A τ c j := by
  have path := g.classified hj
  rw [eq] at path
  exact path

theorem finish (hj : j ∈ ν.support) :
    j.value = Moves.clip A u ((request P h A j.state).finish (Issued.read n j.state.mem)) := by
  have path := g.classified hj
  cases eq : request P h A j.state with
  | padding | rejected =>
    rw [eq] at path
    rw [path.2.2.1,(NetTape.finish_failure _).1,IssuedClip.clip_zero]
    exact path.2.2.2
  | ask c => exact (g.asked hj eq).answer

theorem zero (hj : j ∈ ν.support)
    (fail : Issued.read n j.state.mem = none ∨ Issued.read n j.state.mem = some 0) :
    j.value = 0 ∧ Edge.RowAt j.state.mem o (0 : Coeff n) := by
  have z : j.value = 0 := by
    rw [g.finish hj]
    rcases fail with h₁|h₂
    · rw [h₁,(NetTape.finish_failure _).1,IssuedClip.clip_zero]
    · rw [h₂,(NetTape.finish_failure _).2,IssuedClip.clip_zero]
  exact ⟨z,z ▸ (g.result hj).row⟩

theorem clipped (hj : j ∈ ν.support) :
    let raw := (request P h A j.state).finish (Issued.read n j.state.mem)
    ‖point A j.value‖ ≤ (2:ℝ)^u ∧
    (‖point A raw‖ ≤ (2:ℝ)^u → j.value = raw) ∧
    ((2:ℝ)^u < ‖point A raw‖ → j.value = 0) := by
  intro raw
  rw [g.finish hj]
  exact ⟨Moves.clip_bound A u raw,Moves.clip_of_le A,Moves.clip_of_gt A⟩

/-- A supported return exists for every bit assignment. -/
theorem reaches (x : NetTape.Tape n h) :
    ∃ j ∈ ν.support, sample P n h j.state = x ∧
      j.state ∈ (run H j.ticks s).support ∧ request P h A j.state = NetTape.prepare A h x := by
  have mem : x ∈ (ν.map fun j => sample P n h j.state).support := by
    rw [g.fair,← TapeRAM.tapeLaw_fair]
    exact TapeRAM.tapeLaw_mem _
  obtain ⟨j,hj,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
  exact ⟨j,hj,eq,g.segment.physical j hj,congrArg (NetTape.prepare A h) eq⟩

/-- The converse direction for issued tapes. Each guest outcome, good or
bad, occurs with its own decoded return on that very tape. -/
theorem reaches_reply {x : NetTape.Tape n h} (eq : NetTape.prepare A h x = .ask c)
    {t : State} (ht : t ∈ (Rect.states S τ c.query).support) :
    ∃ j ∈ ν.support, sample P n h j.state = x ∧ request P h A j.state = .ask c ∧
      Issued.read n j.state.mem = Decode.reply n (ShortBits.cap (IssuedClip.length c)) t.mem ∧
      j.value = Moves.clip A u ((Plan.ask c).finish
        (Decode.reply n (ShortBits.cap (IssuedClip.length c)) t.mem)) := by
  let a := Decode.reply n (ShortBits.cap (IssuedClip.length c)) t.mem
  have hit : (x,Plan.ask c,a,Moves.clip A u ((Plan.ask c).finish a)) ∈
      (ν.map (fun j => observation P o h A j.state)).support := by
    rw [g.joint,← TapeRAM.tapeLaw_fair]
    refine (PMF.mem_support_bind_iff ..).mpr ⟨x,TapeRAM.tapeLaw_mem _,?_⟩
    rw [eq]
    exact (PMF.mem_support_map_iff ..).mpr ⟨a,(PMF.mem_support_map_iff ..).mpr ⟨t,ht,rfl⟩,rfl⟩
  obtain ⟨j,hj,obs⟩ := (PMF.mem_support_map_iff ..).mp hit
  simp only [observation,Prod.mk.injEq] at obs
  exact ⟨j,hj,obs.1,obs.2.1,obs.2.2.1,(funext (g.result hj).row).symm.trans obs.2.2.2⟩

theorem malformed {x : NetTape.Tape n h} (eq : NetTape.prepare A h x = .ask c)
    {t : State} (ht : t ∈ (Rect.states S τ c.query).support)
    (bad : ¬ Decode.Accepts n (ShortBits.cap (IssuedClip.length c)) t.mem) :
    ∃ j ∈ ν.support, sample P n h j.state = x ∧ request P h A j.state = .ask c ∧
      j.state.mem 2 = 0 ∧ j.state.mem 216 = 0 ∧ j.value = 0 ∧
      Edge.RowAt j.state.mem o (0 : Coeff n) := by
  obtain ⟨j,hj,obs,issued,reply,_⟩ := g.reaches_reply eq ht
  have path := g.asked hj issued
  exact ⟨j,hj,obs,issued,path.malformed (reply.trans ((Decode.reply_none_iff path.positive).mpr bad))⟩

end Run
end CVPRelease.MoveOne
