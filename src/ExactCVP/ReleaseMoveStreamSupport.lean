import ExactCVP.ReleaseMoveStreamIndex

/-! # Exact support of all labelled histories and the ordered failure cases -/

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
variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}
variable {μ : PMF (Exit (List (Label m n h)))} {z : Exit (List (Label m n h))}
  {y : Exit (Label m n h)} {xs : List Unit}


theorem mem_iid {α : Type} {q : PMF α} {l : List α} :
    l ∈ (iidList q k).support ↔ l.length = k ∧ ∀ x ∈ l, x ∈ q.support := by
  induction k generalizing l with
  | zero =>
    rw [iidList_zero,PMF.mem_support_pure_iff]
    cases l <;> simp
  | succ k ih =>
    rw [iidList_succ,PMF.mem_support_bind_iff]
    simp only [PMF.mem_support_map_iff,ih]
    cases l with
    | nil => simp
    | cons x l =>
      simp only [List.cons.injEq,List.length_cons,Nat.succ.injEq,List.mem_cons]
      constructor
      · rintro ⟨_,hx,_,⟨len,all⟩,rfl,rfl⟩
        exact ⟨len,fun y hy => hy.elim (fun eq => eq.symm ▸ hx) (all y)⟩
      · rintro ⟨len,all⟩
        exact ⟨x,all x (.inl rfl),l,⟨len,fun y hy => all y (.inr hy)⟩,rfl,rfl⟩

/-- Characterization before projecting away caller-visible labels. -/
theorem mem_trial (l : Label m n h) :
    l ∈ (trial S τ A h u).support ↔
      l.2.1 = NetTape.prepare A h l.1 ∧
      l.2.2.1 ∈ (MoveOne.replies S τ l.2.1).support ∧
      row l = Moves.clip A u (l.2.1.finish l.2.2.1) := by
  rw [trial,PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨x,_,hit⟩
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hit
    exact ⟨rfl,hw,rfl⟩
  · rintro ⟨plan,reply,clip⟩
    refine ⟨l.1,by rw [← TapeRAM.tapeLaw_fair]; exact TapeRAM.tapeLaw_mem _,?_⟩
    rw [← plan]
    exact (PMF.mem_support_map_iff ..).mpr ⟨l.2.2.1,reply,
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl clip.symm))⟩

theorem Run.history (g : Run H S τ A X e P b o h u k s μ) (ls : List (Label m n h)) :
    (∃ z ∈ μ.support, z.value = ls) ↔
      ls.length = k ∧ ∀ l ∈ ls, l ∈ (trial S τ A h u).support := by
  rw [← mem_iid,← g.joint,PMF.mem_support_map_iff]

/-- Every realization of all the tape and reply choices is possible in
the one image, and its final memory contains all rows in the same order. -/
theorem Run.realize (g : Run H S τ A X e P b o h u k s μ) (ls : List (Label m n h))
    (len : ls.length = k) (valid : ∀ l ∈ ls, l ∈ (trial S τ A h u).support) :
    ∃ z ∈ μ.support, z.value = ls ∧ z.state ∈ (run H z.ticks s).support ∧
      read z.state.mem n o k = ls.map row ∧ tapes A h z.state.mem P k = ls.map Prod.fst := by
  obtain ⟨z,hz,rfl⟩ := (g.history ls).mpr ⟨len,valid⟩
  exact ⟨z,hz,rfl,g.segment.physical _ hz,(g.stored hz).rows,(g.stored hz).bits⟩

/-- An arbitrary supported label may be placed between any two supported
lists. The witness includes the state just before its reset and the final row. -/
theorem Run.insert (g : Run H S τ A X e P b o h u k s μ)
    (pre post : List (Label m n h)) (l : Label m n h)
    (len : pre.length + 1 + post.length = k)
    (valid : ∀ a ∈ pre ++ post, a ∈ (trial S τ A h u).support)
    (hit : l ∈ (trial S τ A h u).support) :
    ∃ z ∈ μ.support, z.value = pre ++ l :: post ∧
      ∃ v y ν j, Event H S τ A X e b h u (cap P k h A) (s.pc+3)
        (P+used pre) (o+pre.length*n) post.length v y ν j ∧
        y.value = l ∧ Edge.RowAt z.state.mem (o+pre.length*n) (row l) := by
  have size : (pre ++ l :: post).length = k := by simp only [List.length_append,List.length_cons]; omega
  have all (a) (ha : a ∈ pre ++ l :: post) : a ∈ (trial S τ A h u).support := by
    simp only [List.mem_append,List.mem_cons] at ha
    rcases ha with h|rfl|h
    · exact valid a (List.mem_append_left _ h)
    · exact hit
    · exact valid a (List.mem_append_right _ h)
  obtain ⟨z,hz,eq⟩ := (g.history _).mpr ⟨size,all⟩
  obtain ⟨_,_,v,y,ν,j,f,index,_,_,_,_,_,out,_⟩ := g.index hz pre.length (by omega)
  rw [eq,List.take_left,show k-(pre.length+1) = post.length by omega] at f
  rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self] at index
  have yl : y.value = l := (Option.some.inj index).symm
  exact ⟨z,hz,eq,v,y,ν,j,f,yl,by rw [← yl,f.value]; exact out⟩

theorem local_label {x : NetTape.Tape n h} {p : NetTape.Plan m n}
    (plan : NetTape.prepare A h x = p) (localPlan : p = .padding ∨ p = .rejected) :
    (x,p,none,(0 : Coeff n)) ∈ (trial S τ A h u).support := by
  refine (mem_trial _).mpr ⟨plan.symm,?_,?_⟩
  · rcases localPlan with rfl|rfl <;> exact (PMF.mem_support_pure_iff ..).mpr rfl
  · exact ((congrArg (Moves.clip A u) (NetTape.finish_failure p).1).trans
      (IssuedClip.clip_zero ..)).symm

theorem asked_label {x : NetTape.Tape n h} {c : NetTape.Call m n}
    (plan : NetTape.prepare A h x = .ask c) (guest : v ∈ (Rect.states S τ c.query).support) :
    let w := Decode.reply n (ShortBits.cap (IssuedClip.length c)) v.mem
    (x,NetTape.Plan.ask c,w,Moves.clip A u ((NetTape.Plan.ask c).finish w)) ∈
      (trial S τ A h u).support := by
  intro w
  exact (mem_trial _).mpr ⟨plan.symm,(PMF.mem_support_map_iff ..).mpr ⟨v,guest,rfl⟩,rfl⟩

end CVPRelease.MoveStream
