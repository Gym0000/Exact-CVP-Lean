import ExactCVP.ReleaseLayerJoinPlaced

/-! # Whole placed passes with observable register handoffs -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → CPU, Program → Image, run → execute, addressBits → addrBits

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

variable {W : Window} {a : Table} {p : Buffers} {N B k x l : ℕ} {xs : List (Fin a.u)}
  {P : Image} {s z : CPU}

/-- k counts through the producer. The full execution also pays for
the fourteen moves and the loop over the actual list of occurrences. -/
structure MiddlePhysical (W : Window) (P : Image) (s : CPU) (a : Table) (p : Buffers) (N : ℕ)
    (xs : List (Fin a.u)) (z : CPU) (k : ℕ) : Prop extends
    Placed W P s a p N middle (middleTicks a) (middleWrites a p)
      (MiddleResult a p N s.mem) z (middleSteps a k) where
  producerBound : k ≤ middleBudget a
  joins : ∃ u y : CPU,
    Cut (tight W a N) P s RouteKeysRAM.withMiddle (.seq adapter EmitPairs.emitPairs)
      k (beforeMiddle a p) u ∧
    Middle.Built (p.scan a) a.keys p.ids a.key (Radix.passes a.key xs a.radixBits) a.side u.mem ∧
    u.mem 22 = ((hits a).length : ℤ) ∧
    execute P (k+14) s = PMF.pure y ∧
    AtEmitter (tight W a N) P u a p N (hits a) adapter 14 y z

theorem middle_placed (layout : MiddleSpace W a p N) (h : Entry a p N xs s.mem)
    (live : s.halted = false) (code : At P s.pc (middleCode s.pc)) :
    ∃ z k, MiddlePhysical W P s a p N xs z k := by
  obtain ⟨m,v,out,k,r⟩ := middle_path layout.tighten h
  obtain ⟨z,mem,run⟩ := place (post := MiddleResult a p N s.mem)
    layout.toSpace h r.exact r.steps_le layout.free (r.result layout.tighten h) live code
  subst out
  obtain ⟨u,first,start⟩ := cut (d := .seq adapter EmitPairs.emitPairs) r.producer rfl live code
  subst m
  have suffix := remaining (j := 14+EmitPairs.ticks a.n (hits a).length)
    start.span.run run.small.run
  obtain ⟨y,endRun⟩ := r.suffix.placed rfl start.live start.continuation suffix run.returned.live
  exact ⟨z,k,run,r.bound,u,y,start,r.built,r.built.answers.physical.count,
    follow start.span.run endRun.adapterRun.span.run,endRun⟩

theorem MiddlePhysical.time_bound (r : MiddlePhysical W P s a p N xs z k)
    (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    z.time ≤ s.time + (a.u+1)*timeRate a.n a.j x l a.u.size (2*N).size
      (addrBits (max W.hi (s.pc+430))) :=
  r.time.trans (Nat.add_le_add_left (middle_price W a N (s.pc+430) hx hr) _)

/-- Both the original quota and the remaining quota can be inspected at
the producer exit. The subtraction is the first instruction of rootAdapter. -/
structure RootPhysical (W : Window) (P : Image) (s : CPU) (a : Table) (p : Buffers) (N B : ℕ)
    (xs : List (Fin a.u)) (z : CPU) (k : ℕ) : Prop extends
    Placed W P s a p N root (rootTicks a B) (rootWrites a p B)
      (RootResult a p N B s.mem) z (rootSteps a B k) where
  producerBound : k ≤ rootBudget a B
  joins : ∃ w u y : CPU,
    Cut (tight W a N) P s (block saveOps)
      (.seq RouteKeysRAM.withRoot (.seq rootAdapter EmitPairs.emitPairs)) 2 {219} w ∧
    Cut (tight W a N) P w RouteKeysRAM.withRoot (.seq rootAdapter EmitPairs.emitPairs)
      k (beforeRoot a p B) u ∧
    RootPass.Built (p.scan a) a.keys p.ids a.key (Radix.passes a.key xs a.radixBits) a.side B u.mem ∧
    u.mem 219 = (B : ℤ) ∧ u.mem 204 = ((B-(topHits a B).length : ℕ) : ℤ) ∧
    execute P (2+k+13) s = PMF.pure y ∧
    AtEmitter (tight W a N) P u a p N (topHits a B) rootAdapter 13 y z

theorem root_placed (layout : RootSpace W a p N B) (h : Entry a p N xs s.mem)
    (quota : s.mem 204 = (B : ℤ)) (level : a.j = 0)
    (live : s.halted = false) (code : At P s.pc (rootCode s.pc)) :
    ∃ z k, RootPhysical W P s a p N B xs z k := by
  obtain ⟨m,q,v,out,k,r⟩ := root_path layout.tighten h quota
  obtain ⟨z,mem,run⟩ := place (post := RootResult a p N B s.mem)
    layout.toSpace h r.exact r.steps_le layout.free (r.result layout.tighten h quota level) live code
  subst out
  obtain ⟨w,first,save⟩ := cut
    (d := .seq RouteKeysRAM.withRoot (.seq rootAdapter EmitPairs.emitPairs)) r.save rfl live code
  subst m
  obtain ⟨u,second,start⟩ := cut (d := .seq rootAdapter EmitPairs.emitPairs)
    r.producer rfl save.live save.continuation
  subst q
  have afterSave := remaining (j := k+(13+EmitPairs.ticks a.n (topHits a B).length))
    save.span.run run.small.run
  have suffix := remaining start.span.run afterSave
  obtain ⟨y,endRun⟩ := r.suffix.placed rfl start.live start.continuation suffix run.returned.live
  have saved := (r.producer.frame 219 layout.saved).trans r.initial
  have left : u.mem 204 = ((B-(topHits a B).length : ℕ) : ℤ) := by
    rw [topHits,← (Chronology.rootPass_visits (Middle.byHome a.key) a.side B).2.1]
    exact r.built.result.quota
  exact ⟨z,k,run,r.bound,w,u,y,save,start,r.built,saved,left,
    follow (follow save.span.run start.span.run) endRun.adapterRun.span.run,endRun⟩

theorem RootPhysical.time_bound (r : RootPhysical W P s a p N B xs z k)
    (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    z.time ≤ s.time + (a.u+B+1)*timeRate a.n a.j x l a.u.size (2*N).size
      (addrBits (max W.hi (s.pc+438))) :=
  r.time.trans (Nat.add_le_add_left (root_price W a N (s.pc+438) B hx hr) _)

end CVPRelease.LayerJoin
