import ExactCVP.ReleaseAuxReturn
import ExactCVP.ReleaseRiseFrame

/-! # Keep the actual child pointer and allocation bound across caller restoration -/
namespace CVPRelease.AuxSeal
open AuxEntry (Job Valid Input)
open LinftySVP.Algorithm (Program State Memory)
open ForestLoop (cursor)
open FlagImage (Stage)
open SpineLaw (Rows)
open CVPRelease.Flow (Exit)
open RiseFrame (Selected Bounded Output)

variable {m n F : ℕ} {j : Job m n} {ok : Valid j} {s x y z : State} {P : Program}
    {xs : Rows j.cur.cols}

def wrapped := RiseFrame.program program

theorem wrapped_length (pc : ℕ) : (wrapped pc).length = 5075 := by
  rw [wrapped,RiseFrame.program_length,length]

theorem Return.selected (h : Return ok x xs y) (eq : j.free = F+9) :
    ∃ R, 265 ≤ R ∧ Selected F (cursor y) R xs y.mem := by
  obtain ⟨R,b,hi,room,rows⟩ := h.data
  exact ⟨R,hi,⟨le_trans (by decide) hi,room,rows⟩,eq ▸ h.advance,h.clean,h.free,b,h.count⟩

theorem Return.bounded (h : Return ok x xs y) (eq : j.free = F+9) :
    Bounded F (x.pc+(program x.pc).length) (last ok).size x.mem xs y := by
  obtain ⟨R,_,sel⟩ := h.selected eq
  have pos : 0 < j.cur.cols := ok.edge.removes.trans_le j.cur.cut_le
  have len : xs.length ≤ cursor y :=
    (Nat.le_mul_of_pos_right _ pos).trans ((Nat.le_add_left ..).trans sel.room)
  refine ⟨⟨by rw [length,h.pc],h.live,⟨h.anchor,?_⟩,_,_,sel⟩,?_⟩
  · intro i lo lt
    exact h.prior i lo (lt.trans_eq eq.symm)
  · rw [sel.width]
    exact max_le (Nat.size_le_size h.cap) (Nat.size_le_size (len.trans h.cap))

structure Wrapped (ok : Valid j) (F : ℕ) (s : State) (xs : Rows j.cur.cols) (z : State) : Prop where
  pc : z.pc = s.pc+5075
  live : z.halted = false
  result : ∃ G R, G ≤ last ok ∧ 265 ≤ R ∧ Output F G R s.mem xs z.mem

noncomputable def charge (ok : Valid j) (F L : ℕ) (s : State) :=
  RiseFrame.timeBound F (RiseFrame.savedWidth s.mem) (last ok).size (price ok L (s.pc+31))

theorem wrap (ok : Valid j) (eq : j.free = F+9) (front : RiseFrame.Input F s.mem)
    (load : ∀ x : State, RiseFrame.Call F s.mem x.mem → x.halted = false → Input j x)
    (live : s.halted = false) (site : Guest.Placed P s.pc (wrapped s.pc)) :
    let ans := SpineLaw.recorded RecPlan.fair j.A j.t (SpineLaw.confidence n) j.parent j.cur
      (SpineLaw.erase j.xs)
    ∃ ν, Stage P s (charge ok F P.length s) ans (Wrapped ok F s) ν ∧
      ν.map (fun e => RiseFrame.readback j.cur.cols e.state.mem) = ans := by
  intro ans
  obtain ⟨first,pl,_⟩ := RiseFrame.sites (slot:=program) site
  obtain ⟨x,pre⟩ := RiseFrame.enter_placed front live first
  rw [← pre.pc] at pl
  obtain ⟨μ,inner,_⟩ := execute ok (load x pre.call pre.live) pl
  have hit := inner
  rw [pre.pc] at hit
  have mid : Stage P x (price ok P.length (s.pc+31)) ans
      (Bounded F (RiseFrame.resumePC program s.pc) (last ok).size x.mem) μ := by
    refine ⟨hit.segment,hit.law,?_⟩
    intro e he
    have h := (inner.post e he).1.bounded eq
    rw [pre.pc] at h
    exact ⟨h,(hit.post e he).2⟩
  obtain ⟨f,br,all⟩ := RiseFrame.compose site pre le_rfl mid
  refine ⟨_,⟨all.segment,all.law,?_⟩,Eq.trans (CVPRelease.Repeat.map_on
    (fun e he => (all.post e he).1.2.2.2.1)) all.law⟩
  intro u hu
  have bill := (all.post u hu).2
  obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  have path := br e he
  have actual := (inner.post e he).1
  obtain ⟨R,hi,sel⟩ := actual.selected eq
  have endpc : (f e).pc = s.pc+5075 := path.pc.trans (congrArg (s.pc+·) (wrapped_length s.pc))
  exact ⟨⟨endpc,path.post.live,_,R,actual.cap,hi,path.post.result.output sel⟩,bill⟩

#print axioms wrapped
#print axioms wrapped_length
#print axioms Return.selected
#print axioms Return.bounded
#print axioms wrap
end CVPRelease.AuxSeal
