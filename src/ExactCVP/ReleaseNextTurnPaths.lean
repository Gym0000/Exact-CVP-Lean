import ExactCVP.ReleaseNextTurnSpec

/-! # Completion of the three nonempty paths and the uniform dispatch law -/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open DenomRAM (addrLen_eq)

variable {P : Program} {s : State} {e : Exits} {d k F n x y L : ℕ} {u q : Grid.Width}

/-- Reserve the already clean interval without a load from either pointer
or any store into the heap. This includes the empty interval. -/
theorem picked (head : Head d k TurnTable.fallback s.mem) (free : s.mem 212 = (F:ℤ))
    (rank : s.mem 240 = (n:ℤ)) (high : 258 ≤ F) (clean : Guest.Clean F s.mem)
    (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    ∃ t, Result P e s t d (k+1) (.pick F n) := by
  let B := (Action.pick F n).width s.pc e d (k+1)
  have bitsEq : B = s.pc.size + e.pickedPC.size + d.size + (k+1).size + F.size + n.size := by
    simp only [B,Action.width,addrLen_eq,addr_eq]
  have site := layout here
  obtain ⟨a,p,out,ap⟩ := head.fetch (B:=B) (by omega) (by omega) (by omega) (by decide)
    (Nat.zero_le _) (Nat.zero_le _) live site
  change a.pc = s.pc+13 at ap
  obtain ⟨b,cert,src,dst,front⟩ := pick_checked (B:=B) out.one
    ((p.frame 212 (by decide)).trans free) ((p.frame 240 (by decide)).trans rank)
    (by omega) (by omega)
  have one := (cert.exactRun.frame 20 (by decide)).trans out.one
  obtain ⟨t,z,tm⟩ := cert.depart one (by omega : e.pickedPC.size ≤ B) p.live
    (by rw [ap]; exact site.pick) (by rw [ap]; exact site.picked)
  have path := p.join z.toPaid
  have fr := z.toPaid.frame
  have zeros : Guest.Clean F t.mem := by
    intro i hi
    exact (path.frame _ (by simp [fetchWrites,pickWrites]; omega)).trans (clean _ hi)
  refine ⟨t,⟨path,z.pc⟩,(fr 150 (by decide)).trans out.next,(fr 151 (by decide)).trans out.left,
    tm.symm ▸ src, tm.symm ▸ dst, tm.symm ▸ front,(path.frame _ (by decide)).trans rank,high,
    fun i => zeros _ (by omega),?_,fun i hi => zeros i (by omega)⟩
  intro i
  rw [zeros _ (Nat.le_add_right ..)]
  simp

theorem direct (head : Head d k ⟨1,x,0⟩ s.mem) (row : Row s.mem x q)
    (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    ∃ t, Result P e s t d (k+1) (.direct x q) := by
  let B := (Action.direct x q).width s.pc e d (k+1)
  have bitsEq : B = s.pc.size + e.directPC.size + d.size + (k+1).size + x.size +
      q.1.size + q.2.size := by simp only [B,Action.width,addrLen_eq,addr_eq]
  have site := layout here
  obtain ⟨a,p,out,ap⟩ := head.select (B:=B) (by omega) (by omega) (by omega) (by decide : 0 < 1)
    (by decide : 1 ≤ 2) (by change x.size ≤ B; omega) (Nat.zero_le _) live site
  change a.pc = s.pc+18 at ap
  obtain ⟨b,cert,pair,tol⟩ := direct_checked (B:=B) out.one out.x (row.keep (fetch_high p.frame))
    (by change x.size ≤ B; omega) (by omega) (by omega)
  have one := (cert.exactRun.frame 20 (by decide)).trans out.one
  obtain ⟨t,z,tm⟩ := cert.depart one (by omega : e.directPC.size ≤ B) p.live
    (by rw [ap]; exact site.direct) (by rw [ap]; exact site.toDirect)
  have path := p.join z.toPaid
  have fr := z.toPaid.frame
  have post : Row t.mem x q := row.keep (by
    intro i hi
    exact path.frame _ (by simp [fetchWrites,directWrites]; omega))
  refine ⟨t,⟨path,z.pc⟩,(fr 150 (by decide)).trans out.next,(fr 151 (by decide)).trans out.left,
    path.frame 212 (by decide),post,tm.symm ▸ pair,tm.symm ▸ tol,by rw [tm,ratio pair],?_⟩
  rw [tm,ratio tol,GridSolve.decode_eq]
  simp

theorem hot (head : Head d k ⟨2,x,y⟩ s.mem) (first : Row s.mem x u) (second : Row s.mem y q)
    (tags : s.mem 122 = (L:ℤ)) (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    ∃ t, Result P e s t d (k+1) (.hot x y u q L) := by
  let B := (Action.hot x y u q L).width s.pc e d (k+1)
  have bitsEq : B = s.pc.size + e.hotPC.size + d.size + (k+1).size + x.size + y.size +
      u.1.size + u.2.size + q.1.size + q.2.size + L.size := by
    simp only [B,Action.width,addrLen_eq,addr_eq]
  have site := layout here
  obtain ⟨a,p,out,ap⟩ := head.select (B:=B) (by omega) (by omega) (by omega) (by decide : 0 < 2)
    (by decide : 2 ≤ 2) (by change x.size ≤ B; omega) (by change y.size ≤ B; omega) live site
  change a.pc = s.pc+24 at ap
  have high := fetch_high p.frame
  obtain ⟨b,cert,pair,cold,tol⟩ := hot_checked (x:=x) (y:=y) (B:=B) out.one out.x out.y
    (first.keep high) (second.keep high) ((p.frame _ (by decide)).trans tags)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have one := (cert.exactRun.frame 20 (by decide)).trans out.one
  obtain ⟨t,z,tm⟩ := cert.depart one (by omega : e.hotPC.size ≤ B) p.live
    (by rw [ap]; exact site.hot) (by rw [ap]; exact site.toHot)
  have path := p.join z.toPaid
  have fr := z.toPaid.frame
  have same (i : ℕ) (hi : 257 ≤ i) : t.mem i = s.mem i :=
    path.frame _ (by simp [fetchWrites,hotWrites]; omega)
  have label := path.frame 122 (by decide)
  have tag := label.trans tags
  have pcold : PairAt t.mem 156 u := tm.symm ▸ cold
  have ptol : PairAt t.mem 154 (L*u.1,u.2) := tm.symm ▸ tol
  obtain ⟨num,den,eq,val⟩ := margin_eq tag pcold ptol
  refine ⟨t,⟨path,z.pc⟩,(fr 150 (by decide)).trans out.next,(fr 151 (by decide)).trans out.left,
    path.frame 212 (by decide),first.keep same,second.keep same,tm.symm ▸ pair,pcold,ptol,
    tag,num,den,?_,by rw [tm,ratio pair],ratio pcold,?_,val⟩
  · rw [den,show t.mem 157 = (u.2:ℤ) from pcold.2]
    exact Int.natCast_pos.mpr first.pos.2
  · rw [eq,GridArgs.margin,GridArgs.margin,label]

/-- One deterministic interval under the exact input of the branch taken. -/
theorem dispatch {a : Action} (input : Input s.mem d k a) (live : s.halted = false)
    (here : At P s.pc (code s.pc e)) :
    ∃ t, Result P e s t d k a ∧ Local P s t (a.fee s.pc e d k) := by
  suffices path : ∃ t, Result P e s t d k a by
    obtain ⟨t,h⟩ := path
    exact ⟨t,h,h.localRun⟩
  cases input with
  | done base empty =>
    obtain ⟨t,p,_,_,left,cur⟩ := done empty live here
    exact ⟨t,p,cur.trans base,left,cur,p.toPaid.frame 212 (by decide)⟩
  | pick h free rank high clean => exact picked h free rank high clean live here
  | direct h row => exact direct h row live here
  | hot h first second tags => exact hot h first second tags live here

#print axioms picked
#print axioms direct
#print axioms hot
#print axioms dispatch

end CVPRelease.NextTurn
