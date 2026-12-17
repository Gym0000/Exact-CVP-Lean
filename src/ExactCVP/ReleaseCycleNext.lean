import ExactCVP.ReleaseCycle

/-! # Closing a dispatch head after every possible physical vote -/
namespace CVPRelease.Cycle
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open Guest
open Adaptive (Move Charge)
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {H Z : Program} {pc h P N p F k base dst r : ℕ} {s t z : State}
    {a : WalkState.State} {x : Block N} {hN : 0 < N}
    {E : Finset ℕ} {T : ℕ → ℕ}

theorem updated (pieces : Parts H pc Z)
    (layout : VoteEnter.Layout N P base dst p F) (hp : 2 ≤ P)
    (ready : VoteEnter.Resident x P base dst h r a p F (Vote.repetitions k) z.mem)
    (live : z.halted = false) (start : z.pc = advancePC pc Z.length)
    (valid : a.Valid h) (ask : a.phase = .ask)
    (bit : z.mem 229 = Verdict.word (WalkState.reply z.mem))
    (sub : WalkAdvance.writes ⊆ E) :
    ∃ u d, Move H E (leave pc h P) z u d ∧
      WalkState.Fixed u.mem N P base dst h r ∧ (WalkState.dispatch z.mem).At h P u.mem ∧
      BlockABI.Encoded u.mem base x ∧ Head pc p F k u := by
  obtain ⟨t,out⟩ := WalkAdvance.placed hp ready.fixed.side ready.cursor valid ask bit live
    (start.symm ▸ pieces.update : Placed H z.pc WalkAdvance.code)
  have pos : t.pc = advancePC pc Z.length + WalkAdvance.ticks := by
    rw [out.next,start,WalkAdvance.text_size]
  have fixed := out.fixed ready.fixed
  obtain ⟨u,jmp,here,same⟩ := back pieces out.move.path.live pos fixed.side hp E
  refine ⟨_,_, join out.move jmp sub (Finset.Subset.refl _),?_,?_,?_,?_⟩
  · rw [same]; exact fixed
  · rw [same,ready.cursor.dispatch bit]; exact out.cursor
  · rw [same]; exact out.encoded ((by decide : 256 ≤ 258).trans layout.low) ready.encoded
  · have high := layout.p_low
    have cap := layout.wire
    have hold (i : ℕ) (h : i = 204 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ F ≤ i) :
        u.mem i = z.mem i := by
      rw [same]
      exact out.same _ (by rw [WalkAdvance.mem_writes]; omega)
    exact ⟨here,(hold _ (by omega)).trans ready.dest,
      (hold _ (by omega)).trans ready.rounds,(hold _ (by omega)).trans ready.ptr,
      (hold _ (by omega)).trans ready.bank,fun i hi => (hold i (by omega)).trans (ready.clean i hi)⟩

theorem return_pc {τ : ℕ} {q : Walk.Query P} {y : Flow.Exit Bool}
    (atPC : t.pc = votePC pc)
    (endVote : Repeat.End Z F p (Vote.repetitions k) τ t (Signed.wire q) y) :
    y.state.pc = advancePC pc Z.length := by
  rw [endVote.next,atPC,Repeat.size,BoolCall.size,votePC,advancePC]
  omega

/-- All writes to the host are within this set, except for the body's
separately charged and restored guest workspace. -/
def allowance (dst p P : ℕ) (extra : Finset ℕ) :=
  VoteEnter.allowance dst p P ∪ WalkAdvance.writes ∪ extra

def site (H Z : Program) (pc h P k base dst p F : ℕ) (T : ℕ → ℕ)
    (tail : Charge) (extra : Finset ℕ) (post : State → Prop) : WalkState.Site where
  program := H
  writes := allowance dst p P extra
  budget := budget pc h P k F p Z T tail
  base := base
  dst := dst
  atNode _ _ := Head pc p F k
  atReturn := post

variable {tail : Charge} {extra : Finset ℕ} {post : State → Prop}

theorem enter_next (pieces : Parts H pc Z) (layout : VoteEnter.Layout N P base dst p F)
    (hp : 2 ≤ P) (fit : N ≤ P) (hx : Fits x h)
    (atNode : WalkState.Here (site H Z pc h P k base dst p F T tail extra post)
      x P h r a s) (ask : a.phase = .ask) (hn : 0 < N) :
    let L := site H Z pc h P k base dst p F T tail extra post
    let q := WalkState.requested hn P s.mem
    ∃ u d, Adaptive.Entry (L.host hn x P h) Z T k q s u F p d ∧
      WalkState.Fixed u.mem N P base dst h r ∧ a.At h P u.mem ∧
      ∀ y, Repeat.End Z F p (Vote.repetitions k) (T P) u (Signed.wire q) y →
        y.state.mem 229 = Verdict.word (WalkState.reply y.state.mem) →
        ∃ v e, Move H L.writes (leave pc h P) y.state v e ∧
          WalkState.Loaded L x P h r (WalkState.dispatch y.state.mem) v := by
  intro L q
  have reg : Head pc p F k s := atNode.site
  obtain ⟨z,i,guard,same,hpc,_⟩ := test pieces atNode.live reg.here atNode.cursor L.writes
  have zp := hpc ask
  have pending : VoteEnter.Pending hn x P base dst h r a p F k z.mem := by
    rw [same]
    exact ⟨⟨atNode.encoded,atNode.params,atNode.cursor,reg.dest,reg.rounds,reg.ptr,reg.bank,
      reg.clean⟩,layout,hp,fit,hx,atNode.bound,atNode.valid,ask,
      WalkState.State.query_valid atNode.valid hn x hp r⟩
  have pl : Placed H z.pc (VoteEnter.linked z.pc Z) := by rw [zp]; exact pieces.service
  obtain ⟨u,d,ret⟩ := VoteEnter.placed (W := VoteEnter.window h P p) (lim := votePC pc)
    pending le_rfl le_rfl guard.path.live (guard.well atNode.well)
    (VoteEnter.parts pl).1 (by rw [zp]; exact le_rfl)
  have loc : u.pc = votePC pc := ret.pc.trans (by rw [zp]; rfl)
  have sub : VoteEnter.allowance dst p P ⊆ L.writes := by
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have eq : q = a.query hn x P h r := by
    rw [← pending.read,same]
  rw [eq]
  refine ⟨u,add i d,⟨join guard ret.move (Finset.Subset.refl _) sub,?_,ret.start,?_⟩,
    ret.done.fixed,ret.done.cursor,?_⟩
  · rw [ret.pc]; exact (VoteEnter.parts pl).2
  · rw [loc]
    exact VoteEnter.call_fits pending.legal Z T k F p (votePC pc)
  · intro y back bit
    have status := ret.done.after layout.low back
    have sub' : WalkAdvance.writes ⊆ L.writes := by
      intro j hj
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hj)
    obtain ⟨v,e,m,f,c,en,hd⟩ := updated pieces layout hp status back.live
      (return_pc loc back) atNode.valid ask bit sub'
    exact ⟨v,e,m, f,c,en,hd⟩

end CVPRelease.Cycle
