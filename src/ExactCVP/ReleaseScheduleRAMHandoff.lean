import ExactCVP.ReleaseScheduleRAMFrame

/-! # Physical boundaries with the external visit

The results here use the existing contracts of FullTile and SignedRAM.
Neither the visit body nor a control transfer is part of the three texts.
-/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open FullTile (Locations)
open Split (BlockId schedule)

variable {a b c d T w i f : ℕ} {m u : Memory} {l : Locations}
  {H Z : Program} {s t v : State} {g : BlockId a b c T} {J : Split.IntInput a b c d}

/-- Start an adjacent prologue and header, stopping before the body. -/
theorem first_visit (h : Positive a b c T) (x : Inputs l a b c d T s.mem)
    (live : s.halted = false)
    (pl : Guest.Placed H s.pc (code prologue s.pc ++ code header (s.pc+24))) :
    ∃ v t, ∃ g : BlockId a b c T,
      Return H prologueOps (prologueWidth l a b c d T) 24 prologueWrites s v ∧
      Return H headerOps (indexWidth a b c) 8 headerWrites v t ∧
      run H 32 s = PMF.pure t ∧ t.pc = s.pc+32 ∧ t.halted = false ∧
      Cursor l a b c d T 0 t.mem ∧ Visit 0 g t.mem ∧ FullTile.Descriptors l d g t.mem ∧
      t.mem 141 = 0 ∧ (∀ j, 142 ≤ j → j ≤ 145 → t.mem j = s.mem j) ∧
      (schedule a b c T)[0]? = some g ∧ g.1.val = 0 ∧ g.2.1.val = 0 ∧ g.2.2.val = 0 := by
  obtain ⟨v,p,start⟩ := prologue_placed h x live (Compile.placed_left pl)
  have next := Compile.placed_right pl
  rw [code_length,prologue_size,← p.next] at next
  obtain ⟨t,q,out⟩ := header_placed h start.active p.live next
  have c0 := start.cursor.after_header q.frame
  refine ⟨v,t,_,p,q,(p.resume 8).trans q.run_eq,?_,q.live,c0,out,
    out.descriptors c0.input,(q.frame 141 (by decide)).trans start.empty,?_,out.index,?_,?_,?_⟩
  · rw [q.next,p.next,Nat.add_assoc]
  · intro j lo hi
    exact ((header_protected q.frame).incumbent j (by omega) hi).trans
      (p.frame j (by rw [mem_prologueWrites]; omega))
  all_goals simp [unrank]

/-- Actual source data and cleanliness at the current padding frontier.
Only the handoff to the external body uses these heap hypotheses. -/
structure Sources (l : Locations) (J : Split.IntInput a b c d) (m : Memory) : Prop where
  layout : FullTile.Layout l a b c d
  xs : Edge.TableAt m l.x J.x
  ys : Edge.TableAt m l.y J.y
  zs : Edge.TableAt m l.z J.z
  clean : Guest.Clean l.pad m

theorem Sources.keep (src : Sources l J m) (same : ∀ k, 256 < k → u k = m k) :
    Sources l J u := by
  have hx := src.layout.hx
  have hy := src.layout.hy
  have hz := src.layout.hz
  have hi := src.layout.high
  exact ⟨src.layout,fun j k => (same _ (by omega)).trans (src.xs j k),
    fun j k => (same _ (by omega)).trans (src.ys j k),
    fun j k => (same _ (by omega)).trans (src.zs j k),
    fun j hj => (same j (by omega)).trans (src.clean j hj)⟩

theorem Sources.input (src : Sources l J m) (ht : 0 < T)
    (bw : FullTile.Bounds w J) (desc : FullTile.Descriptors l d g m) :
    FullTile.Input l w J g m := by
  have ge : l.pad ≤ FullTile.base l.pad T d :=
    (show l.pad ≤ FullTile.src l.pad T d from Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ⟨ht,src.layout,bw,⟨desc,src.xs,src.ys,src.zs⟩,
    fun j hj => src.clean j (ge.trans hj)⟩

theorem header_input (ht : 0 < T) (x : Cursor l a b c d T i s.mem) (pos : 0 < s.mem 150)
    (src : Sources l J s.mem) (bw : FullTile.Bounds w J) (live : s.halted = false)
    (pl : Guest.Placed H s.pc (code header s.pc ++ FullTile.code (s.pc+8))) :
    ∃ t, ∃ g : BlockId a b c T,
      Return H headerOps (indexWidth a b c) 8 headerWrites s t ∧
      Cursor l a b c d T i t.mem ∧ Visit i g t.mem ∧ FullTile.Input l w J g t.mem ∧
      Guest.Placed H t.pc (FullTile.code t.pc) := by
  have h : Positive a b c T := ⟨J.ha,J.hb,J.hc,ht⟩
  obtain ⟨t,g,mv,out,desc,here,_⟩ := at_fullTile h ⟨x.cur,pos⟩ x.input live pl
  have data := src.keep (u := t.mem) (fun k hk => mv.frame k (by rw [mem_headerWrites]; omega))
  exact ⟨t,g,mv,x.after_header mv.frame,out,data.input ht bw desc,here⟩

/-- Frontier returned in 220 for this instance of the external solver. -/
def nextPad (pad T d height : ℕ) := Dock.bank (FullTile.base pad T d) T height

theorem pad_lt (pad T d height : ℕ) : pad < nextPad pad T d height := by
  have hs : pad ≤ FullTile.src pad T d := Nat.le_add_right ..
  have hb : FullTile.src pad T d ≤ FullTile.base pad T d := Nat.le_add_right ..
  exact lt_of_le_of_lt (hs.trans hb) (bank_high ..)

theorem layout_shift (lay : FullTile.Layout l a b c d) (ge : l.pad ≤ f) :
    FullTile.Layout {l with pad := f} a b c d :=
  ⟨lay.hx,lay.hy,lay.hz,lay.ex.trans ge,lay.ey.trans ge,lay.ez.trans ge,lay.high.trans ge⟩

/-- For both a successful signed result and an abort, the returned
frontier supplies the next clean interval. -/
theorem signed_return {τ : ℕ → ℕ} {height : ℕ} {y : Flow.Exit (Option (Coord T))}
    (cur : Cursor l a b c d T i s.mem) (visit : Visit i g s.mem)
    (tile : FullTile.Return H s v l w J g)
    (ret : SignedRAM.End Z τ v (FullTile.base l.pad T d) (Edge.accWidth w d) height y) :
    let F := nextPad l.pad T d height
    Parked s.mem y.state.mem ∧ Cursor l a b c d T i y.state.mem ∧ Visit i g y.state.mem ∧
    y.state.mem 220 = (F : ℤ) ∧ l.pad < F ∧ Sources {l with pad := F} J y.state.mem := by
  intro F
  have keep := (fullTile_parked tile.entry.layout.high tile.frame).trans
    (signed_parked tile.result.resident.low ret.frame)
  have orig := (tile.after_signed ret.frame).1
  have inc : l.pad < F := pad_lt ..
  exact ⟨keep,keep.cursor cur,keep.visit visit,ret.free,inc,
    layout_shift tile.entry.layout inc.le,orig.xs,orig.ys,orig.zs,ret.clean⟩

/-- This general form also permits arbitrary intervening incumbent updates.
Only the actual state at the epilogue and its returned clean tail are used. -/
theorem forward (h : Positive a b c T) (cur : Cursor l a b c d T i s.mem)
    (visit : Visit i g s.mem) (free : s.mem 220 = (f : ℤ))
    (src : Sources {l with pad := f} J s.mem) (live : s.halted = false)
    (pl : Guest.Placed H s.pc (code epilogue s.pc)) :
    ∃ t, Return H epilogueOps (epilogueWidth a b c f) 5 epilogueWrites s t ∧
      Advanced a b c T i f s.mem t.mem ∧ Cursor {l with pad := f} a b c d T (i+1) t.mem ∧
      Sources {l with pad := f} J t.mem ∧ BlockAt g t.mem ∧
      Remaining t.mem ((schedule a b c T).drop (i+1)) ∧
      (∀ j, 141 ≤ j → j ≤ 145 → t.mem j = s.mem j) := by
  obtain ⟨t,mv,e⟩ := epilogue_placed h visit.active free live pl
  exact ⟨t,mv,e,e.cursor cur,src.keep (fun k hk => mv.frame k (by rw [mem_epilogueWrites]; omega)),
    e.block visit.block,e.tail visit.rest,(epilogue_protected mv.frame).incumbent⟩

#print axioms nextPad
#print axioms first_visit
#print axioms header_input
#print axioms signed_return
#print axioms forward

end CVPRelease.ScheduleRAM
