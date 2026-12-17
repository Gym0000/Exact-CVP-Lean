import ExactCVP.ReleaseLayerJoinCost

/-!
# Execution at an arbitrary caller PC

The run, all charges, the narrow prefix envelope and the caller's Runs
certificate share the same physical state and clock index. The operand
bound uses the end of the fragment, independently of the caller's suffix.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, run_add → execute_add, addressBits → addrBits

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table Paid)
open Edge (ExactRun)

variable {W : Window} {a : Table} {p : Buffers} {N B k j c t budget : ℕ} {m v : Mem}
  {xs : List (Fin a.u)} {b d : Text} {E : Finset ℕ} {post : Mem → Prop}
  {P : Image} {s z : CPU}

def limit (s : CPU) (b : Text) := s.pc + (lowered b).size

structure Placed (W : Window) (P : Image) (s : CPU) (a : Table) (p : Buffers) (N : ℕ)
    (b : Text) (budget : ℕ) (E : Finset ℕ) (post : Mem → Prop) (z : CPU) (k : ℕ) : Prop where
  returned : Groups.Returned W (limit s b) P s b budget E post z k
  small : Span (tight W a N) (limit s b) P s z k
  charged : Paid P s z k
  sameRun : Runs W b s.mem budget E (fun w => w = z.mem ∧ post w)
  saved : ∀ j ≤ k, ∀ q ∈ (execute P j s).support,
    SameOutside E s.mem q.mem ∧ Preserved a s.mem q.mem ∧
    RouteKeysRAM.Input a q.mem ∧ Descriptors p N q.mem

theorem place (l : Space W a p N c t) (h : Entry a p N xs s.mem)
    (path : ExactRun (tight W a N) b s.mem v k E) (le : k ≤ budget) (free : Free a E)
    (result : post v) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered b) s.pc)) :
    ∃ z, z.mem = v ∧ Placed W P s a p N b budget E post z k := by
  obtain ⟨z,mem,pc,on,all⟩ := path.steps s rfl
  subst v
  have small := all P live code (limit s b) le_rfl
  have full := expand_span l.wide small
  have writes := path.writes P s rfl live code
  refine ⟨z,rfl,⟨pc,on live,full,le,full.time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _),result,path.frame,path.writes,writes⟩,
    small,RouteKeysRAM.paid_of_run small.run (on live),
    ⟨z.mem,k,(expand_run l.wide path).steps,le,⟨rfl,result⟩,path.frame,path.writes⟩,?_⟩
  intro j hj q hq
  have fr := writes.frame j hj q hq
  have kept := free.keep fr
  exact ⟨fr,kept,kept.input h.input,kept.args h.args⟩

theorem Placed.operands (r : Placed W P s a p N b budget E post z k) {x l : ℕ}
    (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s k W.hi
      (operandBound a.n a.j x l a.u.size (2*N).size (addrBits (max W.hi (limit s b)))) :=
  r.small.prefix.mono le_rfl (operand_le W a N (limit s b) hx hr)

theorem Placed.time (r : Placed W P s a p N b budget E post z k) :
    z.time ≤ s.time + (tight W a N).unit (limit s b) * budget :=
  r.small.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ r.returned.bound) _)

/-- Physical breakpoint with the continuation placed at the return PC. -/
structure Cut (W : Window) (P : Image) (s : CPU) (b d : Text) (k : ℕ)
    (E : Finset ℕ) (z : CPU) : Prop where
  pc : z.pc = limit s b
  live : z.halted = false
  span : Span W (limit s b) P s z k
  charged : Paid P s z k
  frame : SameOutside E s.mem z.mem
  writes : WritePrefix P s k E
  continuation : At P z.pc (fragment ctl (lowered d) z.pc)

theorem cut (path : ExactRun W b m v k E) (mem : s.mem = m)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered (.seq b d)) s.pc)) :
    ∃ z : CPU, z.mem = v ∧ Cut W P s b d k E z := by
  subst m
  obtain ⟨z,out,pc,on,all⟩ := path.steps s rfl
  subst v
  have run := all P live code.first (limit s b) le_rfl
  exact ⟨z,rfl,pc,on live,run,RouteKeysRAM.paid_of_run run.run (on live),
    path.frame,path.writes P s rfl live code.first,pc ▸ code.second⟩

theorem follow {u : CPU} (first : execute P k s = PMF.pure u)
    (second : execute P j u = PMF.pure z) : execute P (k+j) s = PMF.pure z := by
  rw [execute_add,first,PMF.pure_bind,second]

theorem remaining {u : CPU} (first : execute P k s = PMF.pure u)
    (whole : execute P (k+j) s = PMF.pure z) : execute P j u = PMF.pure z := by
  rw [execute_add,first,PMF.pure_bind] at whole
  exact whole

/-- At this breakpoint all nine arguments are genuine register values.
The log observes the indirect transfers in the installed emitter text. -/
structure AtEmitter (W : Window) (P : Image) (s : CPU) (a : Table) (p : Buffers) (N : ℕ)
    (hs : List (Chronology.Hit a.u)) (b : Text) (k : ℕ) (y z : CPU) : Prop where
  adapterRun : Cut W P s b EmitPairs.emitPairs k argRegs y
  input : EmitPairs.Input (p.emit a) a.X a.R hs (2*N) y.mem
  execution : execute P (EmitPairs.ticks a.n hs.length) y = PMF.pure z
  cost : Paid P y z (EmitPairs.ticks a.n hs.length)
  observed : Chunks.Follows P y (EmitPairs.schedule (p.emit a) a.X a.R hs (2*N))

theorem Finish.placed {u : Mem} {hs : List (Chronology.Hit a.u)}
    (r : Finish W a p N hs b k m u z.mem) (mem : s.mem = m) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered (.seq b EmitPairs.emitPairs)) s.pc))
    (whole : execute P (k+EmitPairs.ticks a.n hs.length) s = PMF.pure z) (on : z.halted = false) :
    ∃ y, AtEmitter W P s a p N hs b k y z := by
  obtain ⟨y,out,link⟩ := cut r.moves mem live code
  subst u
  have run := remaining link.span.run whole
  exact ⟨y,link,r.ready,run,RouteKeysRAM.paid_of_run run on,
    r.trace.observed P y rfl link.live link.continuation⟩

end CVPRelease.LayerJoin
