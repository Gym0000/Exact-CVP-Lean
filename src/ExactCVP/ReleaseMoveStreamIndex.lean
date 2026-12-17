import ExactCVP.ReleaseMoveStreamResult

/-! # Locate any labelled call on the physical execution -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}
variable {μ : PMF (Exit (List (Label m n h)))} {z : Exit (List (Label m n h))}
  {y : Exit (Label m n h)} {xs : List Unit}


theorem follow {i j : ℕ} (left : v ∈ (run H i s).support)
    (right : w ∈ (run H j v).support) : w ∈ (run H (i+j) s).support := by
  rw [run_add]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨v,left,right⟩

theorem path_member (path : Traverse.Path (body H S τ A X e b h u D pc) xs s z) :
    z.state ∈ (run H z.ticks s).support := by
  induction path with
  | nil => exact (PMF.mem_support_pure_iff ..).mpr rfl
  | cons head _ ih => exact follow head.member ih

theorem locate (path : Traverse.Path (body H S τ A X e b h u D pc) xs s z)
    (p : Ports P b o u h xs.length e X s.mem) (i : ℕ) (hi : i < xs.length) :
    ∃ l r v y ν j, Event H S τ A X e b h u D pc (P+used (z.value.take i)) (o+i*n)
      (xs.length-(i+1)) v y ν j ∧ z.value[i]? = some y.value ∧
      v ∈ (run H l s).support ∧ z.state ∈ (run H r y.state).support ∧
      z.ticks = l + (y.ticks+r) ∧
      ∀ a, 258 ≤ a → a < o+i*n → a ≠ b-1 → z.state.mem a = v.mem a := by
  induction path generalizing P o i with
  | nil => simp at hi
  | @cons a rest s y z head tail ih =>
    obtain ⟨ν,j,f⟩ := (turn_cycle head p).event
    cases i with
    | zero =>
      refine ⟨0,z.ticks,s,y,ν,j,?_,rfl,(PMF.mem_support_pure_iff ..).mpr rfl,
        path_member tail,by simp,?_⟩
      · simpa only [List.take_zero,used,List.foldr_nil,Nat.add_zero,
          Nat.zero_mul,List.length_cons,Nat.add_sub_cancel] using f
      · intro a ha lt ne
        rw [Nat.zero_mul,Nat.add_zero] at lt
        have := p.room.outputEnd
        have keep := (stored tail f.ports).kept
        exact (keep a ha (by omega) ne (by rw [mem_rg]; omega)).trans
          (f.high a ha (by omega) ne (by rw [mem_rg]; omega))
    | succ i =>
      obtain ⟨l,r,v,w,ξ,t,ev,index,left,right,eq,keep⟩ := ih f.ports i (by simpa using hi)
      refine ⟨y.ticks+l,r,v,w,ξ,t,?_,index,follow head.member left,right,?_,?_⟩
      · simp only [List.take_succ_cons,used_cons,List.length_cons,Nat.succ_sub_succ_eq_sub,
          Nat.succ_mul,← Nat.add_assoc]
        rw [show o+i*n+n = o+n+i*n by omega]
        exact ev
      · change y.ticks + z.ticks = _
        omega
      · rw [Nat.succ_mul,show o+(i*n+n) = o+n+i*n by omega]
        exact keep

/-- The reset and branch in this indexed witness run in the same host
as the initial draw, every previous call and the whole suffix. -/
theorem Run.index (g : Run H S τ A X e P b o h u k s μ) (hz : z ∈ μ.support)
    (i : ℕ) (hi : i < k) :
    ∃ l r v y ν j, Event H S τ A X e b h u (cap P k h A) (s.pc+3)
        (P+used (z.value.take i)) (o+i*n) (k-(i+1)) v y ν j ∧
      z.value[i]? = some y.value ∧ v ∈ (run H l s).support ∧
      j.state ∈ (run H (l+j.ticks) s).support ∧ run H 20 j.state = PMF.pure y.state ∧
      z.state ∈ (run H r y.state).support ∧ z.ticks = l + (j.ticks + 20 + r) ∧
      Edge.RowAt z.state.mem (o+i*n) j.value ∧
      ∀ a ∈ rg o (i*n), v.mem a = z.state.mem a ∧
        j.state.mem a = z.state.mem a ∧ y.state.mem a = z.state.mem a := by
  have row := g.rowAt hz i hi
  obtain ⟨v,init,_,p,t,path,rfl⟩ := g.visit hz
  obtain ⟨l,r,w,y,ν,j,ev,index,left,right,eq,keep⟩ := locate (P := P) (o := o) path
    (by rw [List.length_replicate]; exact p) i (by rw [List.length_replicate]; exact hi)
  rw [List.length_replicate] at ev
  have pre := follow init.member left
  refine ⟨3+l,r,w,y,ν,j,ev,index,pre,follow pre (ev.draw.segment.physical _ ev.supported),
    ev.after.control.law,right,?_,?_,?_⟩
  · change 3 + t.ticks = _
    simp only [eq,ev.ticks,Nat.add_assoc]
  · have hit := (List.getElem?_eq_some_iff.mp index).choose_spec
    simp only [Exit.after,hit,ev.value] at row
    exact row
  · intro a ha
    have high := g.entry.one.arena.outputHigh
    have away := g.entry.away
    have last := g.entry.outputEnd
    have le := Nat.mul_le_mul_right n hi.le
    rw [mem_rg] at ha away
    have lo : 258 ≤ a := by omega
    have ne : a ≠ b-1 := by omega
    have same := (keep a lo ha.2 ne).symm
    have mid := (ev.draw.result ev.supported).high a lo (by omega) (by rw [mem_rg]; omega)
    exact ⟨same,mid.trans same,(ev.after.control.keep a lo ne).trans (mid.trans same)⟩

end CVPRelease.MoveStream
