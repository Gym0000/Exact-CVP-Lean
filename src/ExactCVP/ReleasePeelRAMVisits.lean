import ExactCVP.ReleasePeelRAMActive

/-! # Breakpoints and stable arrays at every level -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open Edge (ExactRun)
open LayerJoin (follow)

variable {a : Source} {W : Window} {P : Image} {s z y : CPU} {B i k t : ℕ}

theorem descend_level (a : Source) (i : ℕ) : (descend a i).j = a.j-i := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [descend,ih,next_level]
    omega

theorem bottom_descend (hi : i ≤ a.j) : bottom (descend a i) = bottom a := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    have dep : a.j = (a.j-1)+1 := by omega
    exact (ih (a := nextSource a) (by rw [next_level]; omega)).trans (bottom_step dep).symm

theorem History.entry (hist : History W P B a s z k) : Entry a B s.mem := by
  cases hist with
  | done _ e _ _ => exact e
  | more step _ => exact step.start

theorem History.remainder (hist : History W P B a s z k) (h : Valid a) (ok : Enough W a B) :
    LoopReturn W P a B s z k := by
  induction hist with
  | done level e run mem => exact exit_return h e level ok run mem
  | @more a s _ _ _ _ _ _ _ _ step _ ih =>
    have pos := step.on
    rw [step.start.input.level] at pos
    exact loop_more (j := a.j-1) (by omega) step (ih step.nextValid step.nextEnough)

/-- Cut an existing execution without choosing a new clock for its suffix. -/
theorem History.cut (hist : History W P B a s z k) (hi : i ≤ a.j)
    (h : Valid a) (ok : Enough W a B) (live : s.halted = false) :
    ∃ u : CPU, ∃ f l, f+l = k ∧ execute P f s = PMF.pure u ∧ u.pc = s.pc ∧
      u.halted = false ∧ Valid (descend a i) ∧ Enough W (descend a i) B ∧
      History W P B (descend a i) u z l := by
  induction i generalizing a s k with
  | zero => exact ⟨s,0,k,Nat.zero_add _,rfl,rfl,live,h,ok,hist⟩
  | succ i ih =>
    cases hist with
    | done level => omega
    | @more _ _ _ _ _ _ back _ t tail step rest =>
      obtain ⟨u,f,l,len,beg,pc,on,hb,wide,suffix⟩ := ih rest (by rw [next_level]; omega)
        step.nextValid step.nextEnough step.live
      exact ⟨u,cycleTicks a t+f,l,by rw [Nat.add_assoc,len],follow step.run beg,
        pc.trans step.pc,on,hb,wide,suffix⟩

/-- A guard marks the first tick after exactly i complete middle passes.
The remaining program is the same text at the same PC. -/
structure Guard (W : Window) (P : Image) (a : Source) (B : ℕ) (s z : CPU)
    (k i : ℕ) (u : CPU) (f : ℕ) : Prop where
  elapsed : f ≤ k
  run : execute P f s = PMF.pure u
  pc : u.pc = s.pc
  live : u.halted = false
  entry : Entry (descend a i) B u.mem
  tail : ∃ y q w l t, f+l+finishTicks (bottom a) t = k ∧
    History W P B (descend a i) u y l ∧ Root W P (bottom a) B y q w z t
  suffix : execute P (k-f) u = PMF.pure z
  path : ExactRun W program u.mem z.mem (k-f) (writes (descend a i) B)
  saved : ∀ j ≤ k-f, ∀ v ∈ (execute P j u).support,
    SameOutside (writes (descend a i) B) u.mem v.mem

theorem SplitRun.guard (r : SplitRun W P a B s z k) (h : Valid a) (ok : Enough W a B)
    (live : s.halted = false) (atPC : At P s.pc (code s.pc)) (hi : i ≤ a.j) :
    ∃ u f, Guard W P a B s z k i u f := by
  obtain ⟨y,q,w,m,t,walk,top,_,_,_,len⟩ := r.parts
  obtain ⟨u,f,l,eq,beg,pc,on,hb,wide,hist⟩ := walk.history.cut hi h ok live
  have rest := hist.remainder hb wide
  have path := LayerJoin.append rest.path top.path
  have total : k-f = l+finishTicks (bottom a) t := by omega
  have exactPath : ExactRun W program u.mem z.mem (k-f) (writes (descend a i) B) := by
    rw [total,writes,bottom_descend hi]
    exact path
  have image : At P u.pc (code u.pc) := pc.symm ▸ atPC
  refine ⟨u,f,by omega,beg,pc,on,hist.entry,⟨y,q,w,l,t,by omega,hist,top⟩,
    ?_,exactPath,?_⟩
  · rw [total]
    exact follow rest.run top.run
  · exact fun j hj v hv => (exactPath.writes P u rfl on image).frame j hj v hv

variable {u : CPU} {f : ℕ}

theorem Guard.level (g : Guard W P a B s z k i u f) :
    u.mem 102 = ((a.j-i : ℕ) : ℤ) := by rw [g.entry.input.level,descend_level]

theorem Guard.advance (g : Guard W P a B s z k i u f) :
    u.mem 113 = ((a.p + i*a.n + traffic a i*(a.n+10) : ℕ) : ℤ) := by
  rw [g.entry.input.free,drift]

/-- This occurrence of the middle call is a subrun of the original image
and ends before the final guard. -/
theorem Guard.visit (g : Guard W P a B s z k i u f) (hi : i < a.j) :
    ∃ x w v y back t, Round W P (descend a i) B u x w v y back t ∧ x.pc = s.pc+3 ∧
      execute P (f+1) s = PMF.pure x ∧
      execute P (f+1+(LayerInit.ticks (descend a i).u+t)) s = PMF.pure v ∧
      execute P (f+cycleTicks (descend a i) t) s = PMF.pure back ∧
      f+cycleTicks (descend a i) t < k := by
  obtain ⟨z',_,_,l,d,len,hist,_⟩ := g.tail
  unfold finishTicks at len
  cases hist with
  | done level => rw [descend_level] at level; omega
  | more step _ =>
    exact ⟨_,_,_,_,_,_,step,step.site.trans (congrArg (·+3) g.pc),
      follow g.run step.test,follow (follow g.run step.test) step.linked.returned.span.run,
      follow g.run step.run,by omega⟩

theorem Guard.stable (g : Guard W P a B s z k i u f) (j : ℕ) (lo : f ≤ j) (hi : j ≤ k)
    (v : CPU) (hv : v ∈ (execute P j s).support) (q : ℕ) (high : 256 < q)
    (prior : q < (descend a i).p) : v.mem q = u.mem q := by
  have atTail : v ∈ (execute P (j-f) u).support := by
    rw [← Nat.add_sub_of_le lo,LinftySVP.Algorithm.run_add,g.run,PMF.pure_bind] at hv
    exact hv
  exact g.saved _ (by omega) v atTail q (fun hit => prior.not_ge (writes_high high hit).1)

/-- The input rows and paths at each level remain resident at final return. -/
theorem Guard.resident (g : Guard W P a B s z k i u f) (h : Valid (descend a i)) :
    LayerJoin.Resident (descend a i).table z.mem := by
  exact resident_transfer g.entry.input.resident (fun q mem =>
    g.path.frame q (fun hit => (h.source mem).2.not_ge (writes_high (h.source mem).1 hit).1))

#print axioms SplitRun.guard
#print axioms Guard.visit
#print axioms Guard.stable
#print axioms Guard.resident

end CVPRelease.PeelRAM
