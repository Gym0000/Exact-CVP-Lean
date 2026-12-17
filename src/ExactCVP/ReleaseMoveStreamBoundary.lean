import ExactCVP.ReleaseMoveStreamEmpty

/-! # Failure, clipping and loop boundary checks -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

open CVP.FixedMoves (point)
variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}
variable {μ : PMF (Exit (List (Label m n h)))} {z : Exit (List (Label m n h))}
  {y : Exit (Label m n h)} {xs : List Unit}


namespace Event
variable (f : Event H S τ A X e b h u D pc P o k s y ν j)
include f

theorem reply : Issued.read n j.state.mem = y.value.2.2.1 := by rw [f.observed]; rfl

theorem missing (bad : y.value.2.2.1 = none) :
    row y.value = 0 ∧ Edge.RowAt y.state.mem o (0 : Coeff n) ∧
    j.state.mem 2 = 0 ∧ j.state.mem 216 =
      (match y.value.2.1 with | .rejected => 1 | _ => 0) := by
  have zero := (f.draw.zero f.supported (.inl (f.reply.trans bad))).1
  have cl := f.classified
  refine ⟨f.value.trans zero,by rw [← zero]; exact f.after.row,?_⟩
  cases plan : y.value.2.1 with
  | rejected | padding =>
    rw [plan] at cl
    exact ⟨cl.2.1,cl.1⟩
  | ask c =>
    rw [plan] at cl
    obtain ⟨flag,tag,_⟩ := (show MoveOne.Asked .. from cl).malformed (f.reply.trans bad)
    exact ⟨flag,tag⟩

theorem zero_reply (ok : y.value.2.2.1 = some 0) :
    j.state.mem 2 = 1 ∧ row y.value = 0 ∧ Edge.RowAt y.state.mem o (0 : Coeff n) := by
  have eq := f.reply.trans ok
  have zero := (f.draw.zero f.supported (.inr eq)).1
  refine ⟨?_,f.value.trans zero,by rw [← zero]; exact f.after.row⟩
  rw [Issued.read,Decode.observe] at eq
  split at eq
  · assumption
  · contradiction

theorem cutoff :
    let raw := y.value.2.1.finish y.value.2.2.1
    (‖point A raw‖ ≤ (2:ℝ)^u → row y.value = raw) ∧
    ((2:ℝ)^u < ‖point A raw‖ → row y.value = 0) := by
  intro raw
  rw [f.finish.2]
  exact ⟨Moves.clip_of_le A,Moves.clip_of_gt A⟩

end Event

namespace Boundary

/-- Splice a malformed physical answer at an arbitrary position, keeping
both the prefix and the suffix, the parser flags and the real zero row. -/
theorem malformed (g : Run H S τ A X e P b o h u k s μ)
    {x : NetTape.Tape n h} {c : NetTape.Call m n}
    (plan : NetTape.prepare A h x = .ask c) (guest : v ∈ (Rect.states S τ c.query).support)
    (bad : ¬ Decode.Accepts n (ShortBits.cap (IssuedClip.length c)) v.mem)
    (pre post : List (Label m n h)) (len : pre.length + 1 + post.length = k)
    (valid : ∀ a ∈ pre ++ post, a ∈ (trial S τ A h u).support) :
    ∃ z ∈ μ.support, z.value = pre ++ (x,.ask c,none,0) :: post ∧
      Edge.RowAt z.state.mem (o+pre.length*n) (0 : Coeff n) ∧
      ∃ w y ν j, Event H S τ A X e b h u (cap P k h A) (s.pc+3)
        (P+used pre) (o+pre.length*n) post.length w y ν j ∧
        y.value = (x,.ask c,none,0) ∧ Issued.read n j.state.mem = none ∧
        j.state.mem 2 = 0 ∧ j.state.mem 216 = 0 := by
  have pos : 0 < n := by
    by_contra! no
    obtain rfl := Nat.eq_zero_of_le_zero no
    have off := NetTape.rank_zero A h x
    rw [plan] at off
    contradiction
  have hit := asked_label (u := u) plan guest
  simp only [(Decode.reply_none_iff pos).mpr bad,(NetTape.finish_failure _).1,
    IssuedClip.clip_zero] at hit
  obtain ⟨z,hz,hist,w,y,ν,j,f,yl,out⟩ := g.insert pre post _ len valid hit
  have none : y.value.2.2.1 = Option.none := by rw [yl]
  obtain ⟨_,_,flag,tag⟩ := f.missing none
  rw [yl] at tag
  exact ⟨z,hz,hist,out,w,y,ν,j,f,yl,f.reply.trans none,flag,tag⟩

open MoveInit.Boundary (badBins saturated evenPivot)

variable {Y : Mat m 1} {B : Basis m 1}

/-- The single-iteration fall-through, with a padded plan and no guest call. -/
theorem single {ξ : PMF (Exit (List (Label m 1 2)))}
    (g : Run H S τ B Y e P b o 2 u 1 s ξ) :
    ∃ z ∈ ξ.support, z.value = [(badBins,.padding,none,0)] ∧
      z.state.mem o = 0 ∧ z.state.mem 104 = ((o+1 : ℕ) : ℤ) ∧
      z.state.mem (b-1) = 0 ∧ z.state.pc = s.pc + (code s.pc S).length := by
  have hit := local_label (S := S) (τ := τ) (u := u) (MoveInit.Boundary.padding_plan B) (.inl rfl)
  obtain ⟨z,hz,eq⟩ := (g.history [(badBins,.padding,none,0)]).mpr
    ⟨rfl,by simpa only [List.forall_mem_singleton] using hit⟩
  have row := g.rowAt hz 0 (by decide)
  simp only [eq,List.getElem_cons_zero,Nat.zero_mul,Nat.add_zero] at row
  exact ⟨z,hz,eq,row 0,(g.exit hz).2.1,(g.exit hz).1,(g.result hz).pc⟩

/-- Rejected pivot, signed call with any supported reply, rejected pivot.
The variable middle allocation changes the tape location of the last draw. -/
theorem mixed {ξ : PMF (Exit (List (Label m 1 0)))}
    (g : Run H S τ B Y e P b o 0 u 3 s ξ) (guest : v ∈ (Rect.states S τ B).support) :
    let c : NetTape.Call m 1 := ⟨B,1,-1⟩
    let w := Decode.reply 1 (ShortBits.cap (IssuedClip.length c)) v.mem
    let r := Moves.clip B u ((NetTape.Plan.ask c).finish w)
    ∃ z ∈ ξ.support,
      z.value = [(evenPivot,.rejected,none,0),(saturated,.ask c,w,r),(evenPivot,.rejected,none,0)] ∧
      read z.state.mem 1 o 3 = [0,r,0] ∧ z.state.mem o = 0 ∧
      z.state.mem (o+1) = r 0 ∧ z.state.mem (o+2) = 0 ∧
      tapes B 0 z.state.mem P 3 = [evenPivot,saturated,evenPivot] := by
  intro c w r
  let a : Label m 1 0 := (evenPivot,.rejected,none,0)
  let d : Label m 1 0 := (saturated,.ask c,w,r)
  have ha : a ∈ (trial S τ B 0 u).support :=
    local_label (MoveInit.Boundary.nonunit_plan B) (.inr rfl)
  have hd : d ∈ (trial S τ B 0 u).support :=
    asked_label (MoveInit.Boundary.exhausted_plan B) guest
  obtain ⟨z,hz,eq,_,rows,ts⟩ := g.realize [a,d,a] rfl (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies]
    exact ⟨ha,hd,ha,fun _ => trivial⟩)
  have zero := g.rowAt hz 0 (by decide)
  have one := g.rowAt hz 1 (by decide)
  have two := g.rowAt hz 2 (by decide)
  simp only [eq,List.getElem_cons_succ,List.getElem_cons_zero,Nat.mul_one,Nat.add_zero] at zero one two
  exact ⟨z,hz,eq,rows,zero 0,one 0,two 0,ts⟩

end Boundary
end CVPRelease.MoveStream
