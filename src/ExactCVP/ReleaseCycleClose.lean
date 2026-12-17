import ExactCVP.ReleaseCycleNext
import ExactCVP.ReleaseWalkFinish

/-! # The closed physical search loop, including the abort sanitization -/
namespace CVPRelease.Cycle
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {H Z : Program} {pc h P N p F k base dst r tape : ℕ} {s t z : State}
    {a : WalkState.State} {x : Block N} {hN : 0 < N} {T : ℕ → ℕ}

def body (pc : ℕ) (Z : Program) : Program :=
  loop pc Z ++ WalkFinish.code (finishPC pc Z.length)

def code (pc : ℕ) (Z : Program) : Program :=
  WalkInit.code pc ++ body (pc+82) Z

theorem body_length (pc : ℕ) (Z : Program) : (body pc Z).length = 275 + 16*Z.length := by
  rw [body,List.length_append,length_loop,WalkFinish.code_length,WalkFinish.length]
  omega

theorem code_length (pc : ℕ) (Z : Program) : (code pc Z).length = 357 + 16*Z.length := by
  rw [code,List.length_append,WalkInit.code_length,body_length]
  omega

structure Returned (pc len F : ℕ) (t : State) : Prop where
  next : t.pc = finishPC pc len + WalkFinish.length
  clean : Guest.Clean F t.mem
  zero : t.mem 250 = 0 → t.mem 251 = 0 ∧ t.mem 252 = 0 ∧ t.mem 253 = 0

def closed (H Z : Program) (pc N h P k base dst tape p F : ℕ) (T : ℕ → ℕ) :=
  site H Z pc h P k base dst p F T (WalkFinish.budget h base P (finishPC pc Z.length))
    (WalkFinish.writes ∪ WalkInit.writes tape N h) (Returned pc Z.length F)

theorem connectors (pl : Guest.Placed H pc (body pc Z)) (hn : 0 < N)
    (hp : 2 ≤ P) (fit : N ≤ P) (hx : Fits x h)
    (layout : VoteEnter.Layout N P base dst p F) (tape k : ℕ) (T : ℕ → ℕ) :
    WalkState.Local (closed H Z pc N h P k base dst tape p F T) hn x P h Z T k := by
  have pieces := parts (Compile.placed_left (show Guest.Placed H pc
    (loop pc Z ++ WalkFinish.code (finishPC pc Z.length)) from pl))
  let L := closed H Z pc N h P k base dst tape p F T
  constructor
  · intro r a s node ask _ q _
    obtain ⟨u,d,entry,fixed,cursor,later⟩ := enter_next pieces layout hp fit hx node ask hn
    exact ⟨u,F,p,d,entry,fixed,cursor,fun y ret _ _ bit => later y ret bit⟩
  · intro r a s node stop
    have reg : Head pc p F k s := node.site
    obtain ⟨z,i,guard,same,_,hpz⟩ := test pieces node.live reg.here node.cursor L.writes
    have zp := hpz stop
    have tail : At H z.pc (WalkFinish.code z.pc) := by
      rw [zp]
      have here := Compile.placed_right (show Guest.Placed H pc
        (loop pc Z ++ WalkFinish.code (finishPC pc Z.length)) from pl)
      rw [length_loop] at here
      exact here
    have fixed : WalkState.Fixed z.mem N P base dst h r := same.symm ▸ node.params
    have enc : BlockABI.Encoded z.mem base x := same.symm ▸ node.encoded
    have cursor : a.At h P z.mem := same.symm ▸ node.cursor
    obtain ⟨t,ret⟩ := WalkFinish.placed hn fit hp ((by decide : 256 < 258).trans_le layout.low)
      hx fixed enc cursor node.valid stop guard.path.live tail
    have sub : WalkFinish.writes ⊆ L.writes := fun _ hi =>
      Finset.mem_union_right _ (Finset.mem_union_left _ hi)
    have mv := join guard ret.move (Finset.Subset.refl _) sub
    rw [zp] at mv
    have done : Returned pc Z.length F t := by
      refine ⟨ret.next.trans (by rw [zp]),?_,?_⟩
      · intro j hj
        have := layout.p_low
        have := layout.wire
        have e := ret.frame j (by rw [WalkFinish.mem_writes]; omega)
        rw [e,same]; exact reg.clean j hj
      · have words := ret.words
        rw [WalkState.selected_eq hn cursor fixed enc] at words
        cases he : verify hn x a.candidate with
        | none =>
          rw [he] at words
          exact fun _ => ⟨words.first,words.second,words.third⟩
        | some y =>
          rw [he] at words
          have yes : t.mem 250 = 1 := words.status
          intro zero
          omega
    exact ⟨t, _, mv, done, by rw [← same]; exact ret.words⟩

end CVPRelease.Cycle
