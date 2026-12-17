import ExactCVP.ReleaseRoundBody

/-! # Three actual successor PCs, with the single zero competitor paid in place -/
namespace CVPRelease.RoundImage
open LinftySVP.Algorithm (Program State Memory)
open TurnTable (Request)
open Spec (Coeff)
open NextTurn (Action current resolve)
open FlagImage (Local Stage)
open OnlineLimit (improve)
variable {m n : ℕ}

def fees (r : Core m n) (b : Branches) (pc D H : ℕ) : TrialFold.Fees :=
  let test := inspect r b pc
  let score := scoreFee r b pc
  ⟨test + (D + directJump r b pc + score),test + (H + score),test + score,finishFee r b pc⟩

noncomputable def draw (r : Core m n) :=
  TrialFold.act r.B r.t r.source r.source r.search

variable {r : Core m n} {b : Branches} {s z v : State} {P : Program}
    {pc d F D H : ℕ} {rs : List Request} {x : Option (Coeff n)} {item : Request}

theorem booked (h : Loop r pc (item::rs) x s d F) :
    F + TrialFold.fee r.growth item + r.charge rs ≤ r.top := by
  have room := h.room
  rw [Core.charge,List.map_cons,List.sum_cons,← Nat.add_assoc] at room
  exact room

theorem zero (base : Base r) (loc : Sites P b pc)
    (h : Loop r pc (TurnTable.fallback::rs) x s d F) :
    ∃ μ, Stage P s (inspect r b pc + scoreFee r b pc) (PMF.pure (0:Coeff n))
      (fun y => Ready r pc rs (improve r.B r.t x (some y))) μ := by
  obtain ⟨u,path,move⟩ := run base h loc
  obtain ⟨table,cache⟩ := after h path
  have port := h.ports base
  have act : current s.mem (TurnTable.fallback::rs) = .pick F n := by
    simp [current,resolve,TurnTable.fallback,port.free,port.rank]
  rw [act] at path
  obtain ⟨ptr,free,_,_,_,row,_,clean⟩ := path.out
  have low := h.low
  have hi := base.floor
  have charge : F+r.growth.fallback+r.charge rs ≤ r.top := booked h
  have size := base.fallback
  have inc := cache.keep (Nat.le_add_right F n) le_rfl (u:=u.mem)
    (fun _ _ _ => rfl) rfl rfl rfl
  have mark : Candidate r b pc rs x (d+3) 0 u :=
    ⟨path.path.pc,move.live,move.well h.well,table,F,F+n,ptr,free,by omega,by omega,
      clean,⟨by change 265 ≤ F;omega,le_rfl,row,fun _ => Nat.zero_le _⟩,inc⟩
  obtain ⟨y,score,done⟩ := update base loc mark
  exact Stage.point (move.join score) _ done

theorem first (base : Base r) (loc : Sites P b pc) (calls : Calls P r b pc D H)
    (i : ℕ) (hi : i < r.refs.xs.length)
    (h : Loop r pc (TurnTable.direct r.refs.X i::rs) x s d F) :
    ∃ μ, Stage P s (inspect r b pc + (D+directJump r b pc+scoreFee r b pc))
      (directLaw r r.refs.xs[i]) (fun y => Ready r pc rs (improve r.B r.t x (some y))) μ := by
  obtain ⟨u,path,move⟩ := run base h loc
  obtain ⟨table,cache⟩ := after h path
  have act : current s.mem (TurnTable.direct r.refs.X i::rs) =
      .direct (r.refs.X+2*i) r.refs.xs[i] := by
    simp [current,resolve,TurnTable.direct,(h.table.cold i hi).pair_eq]
  have ports := path.ports (h.ports base)
  rw [act] at path ports
  have entry : Begin r rs (d+3) F r.growth.direct x u :=
    ⟨move.live,move.well h.well,table,cache,ports.free,ports.clean,h.low,booked h⟩
  have pc₁ : u.pc = cold pc := path.path.pc
  obtain ⟨_,stage⟩ := calls.direct _ _ _ _ _ i hi entry pc₁ (by rw [pc₁]; exact loc.direct)
    path.out.2.2.1 path.out.2.2.2.1
  obtain ⟨_,jumped⟩ := stage.next (c:=directJump r b pc)
    (after:=Candidate r b pc rs x (d+3)) id
    (fun _ _ out => return_direct base loc entry out)
  rw [PMF.map_id] at jumped
  obtain ⟨_,scored⟩ := compute base loc jumped
  exact scored.before move

theorem second (base : Base r) (loc : Sites P b pc) (calls : Calls P r b pc D H)
    (i j : ℕ) (hi : i < r.refs.xs.length) (hj : j < r.refs.ys.length)
    (h : Loop r pc (TurnTable.trial r.refs.X r.refs.Y i j::rs) x s d F) :
    ∃ μ, Stage P s (inspect r b pc + (H+scoreFee r b pc))
      (pairLaw r r.refs.xs[i] r.refs.ys[j])
      (fun y => Ready r pc rs (improve r.B r.t x (some y))) μ := by
  obtain ⟨u,path,move⟩ := run base h loc
  obtain ⟨table,cache⟩ := after h path
  have ports := path.ports (h.ports base)
  have act : current s.mem (TurnTable.trial r.refs.X r.refs.Y i j::rs) =
      .hot (r.refs.X+2*i) (r.refs.Y+2*j) r.refs.xs[i] r.refs.ys[j] r.refs.labels := by
    simp [current,resolve,TurnTable.trial,(h.table.cold i hi).pair_eq,(h.table.hot j hj).pair_eq,
      (h.ports base).tags]
  rw [act] at path ports
  have entry : Begin r rs (d+3) F r.growth.trial x u :=
    ⟨move.live,move.well h.well,table,cache,ports.free,ports.clean,h.low,booked h⟩
  have pc₁ : u.pc = hot b pc := path.path.pc
  obtain ⟨_,_,_,width,coldPair,margin,_⟩ := path.out
  obtain ⟨μ,stage⟩ := calls.paired _ _ _ _ _ i j hi hj entry pc₁
    (by rw [pc₁];exact loc.paired) width coldPair margin
  have done : Stage P u H (pairLaw r r.refs.xs[i] r.refs.ys[j])
      (Candidate r b pc rs x (d+3)) μ :=
    ⟨stage.segment,stage.law,fun y hy =>
      ⟨candidate base entry (stage.post y hy).1,(stage.post y hy).2⟩⟩
  obtain ⟨_,scored⟩ := compute base loc done
  exact scored.before move

theorem visit (base : Base r) (loc : Sites P b pc) (calls : Calls P r b pc D H)
    (start : Ready r pc (item::rs) x s) :
    ∃ μ, Stage P s (TrialFold.fee (fees r b pc D H) item) (draw r item)
      (fun y => Ready r pc rs (improve r.B r.t x (some y))) μ := by
  obtain ⟨d,F,h⟩ := start
  have fromTable := h.table.valid item List.mem_cons_self
  cases fromTable with
  | pick => exact zero base loc h
  | direct i hi =>
    have eq : draw r (TurnTable.direct r.refs.X i) = directLaw r r.refs.xs[i] := by
      simp [draw,TrialFold.act,TurnTable.interpret,TurnTable.direct,(base.left i hi).pair_eq,directLaw]
    rw [eq]
    exact first base loc calls i hi h
  | hot i j hi hj _ =>
    have eq : draw r (TurnTable.trial r.refs.X r.refs.Y i j) =
        pairLaw r r.refs.xs[i] r.refs.ys[j] := by
      simp [draw,TrialFold.act,TurnTable.interpret,TurnTable.trial,(base.left i hi).pair_eq,
        (base.right j hj).pair_eq,pairLaw]
    rw [eq]
    exact second base loc calls i j hi hj h

#print axioms zero
#print axioms first
#print axioms second
#print axioms visit
end CVPRelease.RoundImage
