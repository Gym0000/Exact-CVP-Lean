import ExactCVP.ReleaseScheduleRAMDirect

/-! # Constructing a complete sequence from local external boundary rules

The caller can choose an arbitrary invariant at header entries and an
arbitrary property of each round, for example its own body semantics.
Only the caller supplies the two gaps. The induction executes both control
fragments using their placement theorems and stops at the final epilogue.
-/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm
open FullTile (Locations)
open Split (BlockId schedule)

variable {a b c d T i : ℕ} {l : Locations} {H : Program} {s : State}
  {P : ℕ → State → Prop} {R : Round a b c T → Prop}

/-- Local obligations for the external visit and continuation. The
continuation is required only after a nonfinal epilogue. -/
structure Interfaces (H : Program) (d : ℕ) (P : ℕ → State → Prop)
    (R : Round a b c T → Prop) : Prop where
  enter : ∀ {i : ℕ} {s : State} {l : Locations}, P i s →
    Cursor l a b c d T i s.mem → 0 < s.mem 150 →
    s.halted = false ∧ Guest.Placed H s.pc headerCode
  visit : ∀ {i : ℕ} {s y : State} {l : Locations} {g : BlockId a b c T},
    P i s → Cursor l a b c d T i s.mem →
    Return H headerOps (indexWidth a b c) 8 headerWrites s y →
    Visit i g y.mem → FullTile.Descriptors l d g y.mem →
    ∃ z : State, ∃ f : ℕ, Carries y.mem z.mem ∧ z.mem 220 = (f : ℤ) ∧
      z.halted = false ∧ Guest.Placed H z.pc epilogueCode ∧
      ∀ t, Return H epilogueOps (epilogueWidth a b c f) 5 epilogueWrites z t →
        Advanced a b c T i f z.mem t.mem →
        R (Round.mk s y z t g f) ∧
        (0 < t.mem 150 → ∃ next : State, Carries t.mem next.mem ∧ P (i+1) next)

/-- A local interface suffices for termination. The countdown selects the
induction length, including when the caller resumes from a proper suffix. -/
theorem sequence_from (h : Positive a b c T) (io : Interfaces H d P R)
    (cur : Cursor l a b c d T i s.mem) (ready : 0 < s.mem 150 → P i s) :
    ∃ rs t, Chain H s rs t ∧ (∀ r ∈ rs, R r) ∧
      rs.map Round.id = (schedule a b c T).drop i ∧ t.mem 150 = 0 ∧
      t.mem 151 = (count a b c T : ℤ) := by
  suffices result : ∃ rs t, Chain H s rs t ∧ ∀ r ∈ rs, R r by
    obtain ⟨rs,t,tr,ok⟩ := result
    obtain ⟨order,zero,last,_⟩ := tr.suffix h cur
    exact ⟨rs,t,tr,ok,order,zero,last⟩
  generalize eq : count a b c T - i = left
  induction left generalizing i l s with
  | zero =>
    have stop := cur.cur.done_iff.mpr (by have := cur.cur.le; omega)
    exact ⟨[],s,.done stop,by simp⟩
  | succ left ih =>
    have hi : i < count a b c T := by omega
    have act := cur.cur.active_iff.mpr hi
    have inv := ready act.pos
    obtain ⟨live,here⟩ := io.enter inv cur act.pos
    rw [← header_image s.pc] at here
    obtain ⟨y,head,picked⟩ := header_placed h act live here
    have desc := picked.descriptors (cur.input.after_header head.frame)
    obtain ⟨z,f,body,free,alive,loc,post⟩ := io.visit inv cur head picked desc
    have back := picked.active.keep (u := z.mem) (fun j lo hi => body j (by omega))
    rw [← epilogue_image z.pc] at loc
    obtain ⟨t,exit,adv⟩ := epilogue_placed h back free alive loc
    have out := adv.cursor (body.cursor (cur.after_header head.frame))
    obtain ⟨ok,link⟩ := post t exit adv
    let r := Round.mk s y z t (unrank i (h.inRange hi)) f
    have valid : Round.Valid H r := ⟨act.pos,head,picked.block,body,free,exit⟩
    by_cases last : i+1 = count a b c T
    · have stop := adv.done_iff.mpr last
      exact ⟨[r],t,.step valid (next := t) (fun _ _ => rfl) (.done stop),by
        intro q hq
        rw [List.mem_singleton] at hq
        exact hq.symm ▸ ok⟩
    · obtain ⟨next,carry,again⟩ := link (adv.more (by omega)).pos
      obtain ⟨rs,u,tr,good⟩ := ih (carry.cursor out) (fun _ => again) (by omega)
      refine ⟨r::rs,u,.step valid carry tr,?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl | within
      · exact ok
      · exact good _ within

/-- From an arbitrary live host placement, form every physical control
return. The only entry condition beyond the input ABI concerns how the
caller exposes its first header after initialization. -/
theorem sequence (h : Positive a b c T) (io : Interfaces H d P R)
    (x : Inputs l a b c d T s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc prologueCode)
    (first : ∀ v, Return H prologueOps (prologueWidth l a b c d T) 24 prologueWrites s v →
      Started l a b c d T v.mem → P 0 v) :
    ∃ v rs t, Return H prologueOps (prologueWidth l a b c d T) 24 prologueWrites s v ∧
      Chain H v rs t ∧ (∀ r ∈ rs, R r) ∧ rs.map Round.id = schedule a b c T ∧
      rs.length = count a b c T ∧ t.mem 150 = 0 ∧ t.mem 151 = (count a b c T : ℤ) ∧
      v.pc - s.pc + (rs.map Round.ticks).sum = 24 + 13*count a b c T := by
  rw [← prologue_image s.pc] at here
  obtain ⟨v,p,start⟩ := prologue_placed h x live here
  obtain ⟨rs,t,tr,ok,_,zero,last⟩ := sequence_from h io start.cursor (fun _ => first v p start)
  obtain ⟨ord,_,_,len,ticks,_⟩ := traversal h x p tr
  exact ⟨v,rs,t,p,tr,ok,ord,len,zero,last,ticks⟩

#print axioms sequence_from
#print axioms sequence

end CVPRelease.ScheduleRAM
