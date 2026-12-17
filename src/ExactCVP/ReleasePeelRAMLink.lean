import ExactCVP.ReleasePeelRAMAdapter

/-! # Keeping the physical clock through composition

An existential budget alone forgets which clock led to the handoff.
Here the same witness certifies both the placed call and its reusable
Steps judgment, so the loop can pay for that very execution.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open Edge (ExactRun)

variable {W V : Window} {P : Image} {s w z : CPU} {m v : Mem} {k L budget : ℕ}
  {b d : Text} {E F : Finset ℕ} {Q : Mem → Prop}

/-- Changing the envelope changes neither the return memory nor the clock. -/
theorem widen (path : ExactRun V b m v k E) (hi : V.hi ≤ W.hi) (width : V.width ≤ W.width) :
    ExactRun W b m v k E := by
  refine ⟨?_,path.frame,path.writes⟩
  intro s mem
  obtain ⟨y,hm,pc,on,all⟩ := path.steps s mem
  refine ⟨y,hm,pc,on,?_⟩
  intro P live atPC L lim
  have run := all P live atPC L lim
  have adr : addrBits (max V.hi L) ≤ addrBits (max W.hi L) :=
    Nat.size_le_size (max_le_max hi le_rfl)
  have word : (V.env L).width ≤ (W.env L).width :=
    Nat.add_le_add_right (Nat.add_le_add width adr) _
  have unit : V.unit L ≤ W.unit L :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 adr) _)
      (Nat.pow_le_pow_left (Nat.succ_le_succ word) 2)
  exact ⟨run.run,run.prefix.mono hi word,
    run.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ unit) _)⟩

theorem certify (path : ExactRun W b s.mem z.mem k E)
    (run : execute P k s = PMF.pure z) (live : s.halted = false)
    (installed : At P s.pc (LayerInit.code b s.pc))
    (limit : s.pc+(lowered b).size ≤ L) (bound : k ≤ budget) (val : Q z.mem) :
    Groups.Returned W L P s b budget E Q z k := by
  obtain ⟨y,_,pc,on,all⟩ := path.steps s rfl
  have span := all P live installed L limit
  have eq : y = z := (PMF.mem_support_pure_iff _ _).mp (by rw [← run,span.run]; simp)
  subst y
  exact ⟨pc,on live,span,bound,span.time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _),val,path.frame,path.writes,
    path.writes P s rfl live installed⟩

variable {a : Source} {c t B : ℕ} {post : Mem → Mem → Prop}

/-- Link once at the actual call site and keep the exact path for the back edge. -/
theorem link (h : Valid a) (input : LayerInit.Input a s.mem)
    (init : LayerInit.Placed P s a c t b Q w) (free : LayerJoin.Free a.table F)
    (tail : Runs (a.window c t) d w.mem budget F (post w.mem))
    (live : s.halted = false) (installed : At P s.pc (LayerInit.code (.seq b d) s.pc)) :
    ∃ z k, LayerInit.Linked P s a c t b d budget F Q post w z k ∧
      ExactRun (a.window c t) (.seq b d) s.mem z.mem (LayerInit.ticks a.u+k)
        (LayerInit.writes a ∪ F) := by
  obtain ⟨v,k,steps,le,value,fr,pre⟩ := tail
  obtain ⟨z,mem,_,_,all⟩ := steps w rfl
  subst v
  have atNext : At P w.pc (LayerInit.code d w.pc) := init.returned.pc.symm ▸ installed.second
  have lim : w.pc+(lowered d).size ≤ LayerJoin.limit s (.seq b d) := by
    rw [init.returned.pc,Nat.add_assoc]
    exact le_rfl
  have right : ExactRun (a.window c t) d w.mem z.mem k F := ⟨steps,fr,pre⟩
  have go := (all P init.returned.live atNext _ lim).run
  have suffix := certify (Q := post w.mem) right go init.returned.live atNext lim le value
  have path := LayerJoin.append init.trace.toExactRun right
  have run := LayerJoin.follow init.returned.span.run go
  have total := Nat.add_le_add_left le (LayerInit.ticks a.u)
  have full := certify (Q := post w.mem) path run live installed le_rfl total value
  refine ⟨z,k,⟨init,atNext,suffix,full,
    ⟨_,_,path.steps,total,⟨rfl,init.returned.value,value⟩,path.frame,path.writes⟩,?_,
    RouteKeysRAM.paid_of_run go suffix.live,RouteKeysRAM.paid_of_run run full.live⟩,path⟩
  intro i hi y hy
  have f := full.writes.frame i hi y hy
  have keep := LayerInit.keep_both h free f
  exact ⟨f,keep,keep.input input⟩

theorem middle_call (h : Valid a) (high : 257 < a.p) (e : Entry a B s.mem)
    (live : s.halted = false) (installed : At P s.pc (LayerInit.code LayerInit.withMiddle s.pc)) :
    ∃ w z k, LayerInit.MiddleLinked P s a w z k ∧
      ExactRun a.midWindow LayerInit.withMiddle s.mem z.mem (LayerInit.ticks a.u+k)
        (LayerInit.middleWrites a) := by
  obtain ⟨w,init⟩ := LayerInit.middle_placed h (LayerInit.middle_high high) e.input live installed.first
  have r := init.returned.value
  exact ⟨w,link (post := LayerInit.MiddleResult a) h e.input init r.space.free
    (LayerJoin.middle_run r.space r.entry) live installed⟩

theorem root_call (h : Valid a) (e : Entry a B s.mem) (quota : s.mem 204 = (B : ℤ))
    (level : a.j = 0) (live : s.halted = false)
    (installed : At P s.pc (LayerInit.code LayerInit.withRoot s.pc)) :
    ∃ w z k, LayerInit.RootLinked P s a B w z k ∧
      ExactRun (a.topWindow B) LayerInit.withRoot s.mem z.mem (LayerInit.ticks a.u+k)
        (LayerInit.rootWrites a B) := by
  obtain ⟨w,init⟩ := LayerInit.root_placed h e.input quota live installed.first
  have r := init.returned.value
  exact ⟨w,link (post := LayerInit.RootResult a B) h e.input init r.space.free
    (LayerInit.root_consumer r.space r.entry r.quota level) live installed⟩

#print axioms widen
#print axioms certify
#print axioms middle_call
#print axioms root_call

end CVPRelease.PeelRAM
