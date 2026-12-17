import ExactCVP.ReleaseAppendRootsBreakpoints

/-!
# Traversal interface

Each turn starts at the guard and ends back at that guard. The final
three exit ticks are separate. The joint observation records the state,
clock and list of per-tree lists, prior to flattening.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)

namespace Forest

open PeelRAM (answer firstFree)

open CVPRelease.Flow (Exit)
open Adaptive (Charge)

variable {n base k : ℕ} {P : Image} {s z : CPU} {cap : Charge}
  {xs : List (Vec n)} {ts : List (Tree n)}

noncomputable def traversal (P : Image) (base : ℕ) (cap : Charge) :
    Traverse.Body (Tree n) (List (Vec n)) where
  host := P
  cost := cap
  law := fun t => PMF.pure t.roots
  ready := fun us s => ∃ ys, Ready base ys us s.mem
  returned := fun t s e => e.value = t.roots ∧ ∃ ys us y j,
    Ready base ys (t::us) s.mem ∧ Round P base t ys us s y e.state j ∧ e.ticks = 1+j+2

theorem clock_mono (h : execute P k s = PMF.pure z) : s.time ≤ z.time :=
  (LayerInit.run_storage (P := P) (s := s) (v := z) (k := k) (by rw [h]; simp)).1

theorem History.run (r : History P base xs ts s z k) : execute P k s = PMF.pure z := by
  induction r with
  | done _ go _ => exact go
  | more head _ ih => exact LayerJoin.follow head.run ih

theorem History.traverse (r : History P base xs ts s z k) (ready : Ready base xs ts s.mem)
    (ticks : k ≤ cap.ticks) (time : z.time ≤ s.time+cap.time) :
    ∃ y f, k = f+3 ∧ execute P f s = PMF.pure y ∧ execute P 3 y = PMF.pure z ∧
      Traverse.Path (traversal P base cap) ts s ⟨ts.map Tree.roots,y,f⟩ := by
  induction r with
  | done _ exit _ => exact ⟨_,0,rfl,rfl,exit,.nil _⟩
  | @more xs ts t s a back z j k head tail ih =>
    have first := clock_mono head.run
    have rest := clock_mono tail.run
    obtain ⟨y,f,len,go,exit,path⟩ := ih head.next (by omega) (by omega)
    let e : Exit (List (Vec n)) := ⟨t.roots,back,1+j+2⟩
    have turn : Traverse.Turn (traversal P base cap) t ts s e := by
      refine ⟨?_,⟨_,head.next⟩,⟨rfl,xs,ts,a,j,ready,head,rfl⟩,?_,?_⟩
      · change back ∈ (execute P (1+j+2) s).support
        rw [head.run]; simp
      · change 1+j+2 ≤ cap.ticks
        omega
      · change back.time ≤ s.time+cap.time
        omega
    exact ⟨_,_,by rw [len,← Nat.add_assoc],LayerJoin.follow head.run go,exit,.cons turn path⟩

/-- Conversely any such traversal path gives the physical representation
of the chronological flattening, with its true length and branch register. -/
theorem flatten {e : Exit (List (List (Vec n)))}
    (path : Traverse.Path (traversal P base cap) ts s e)
    (c : Controller base ts.length xs s.mem) :
    e.value = ts.map Tree.roots ∧ Controller base 0 (xs++e.value.flatten) e.state.mem := by
  induction path generalizing xs with
  | nil => exact ⟨rfl,by simpa using c⟩
  | @cons t ts s y z head _ ih =>
    obtain ⟨value,ys,us,_,_,start,round,_⟩ := head.post
    have eq : xs = ys := c.read.symm.trans start.controller.read
    have len : us.length = ts.length := by
      have count := c.remaining.symm.trans start.controller.remaining
      simpa using count.symm
    have next : Controller base ts.length (xs++y.value) y.state.mem := by
      rw [eq,value,← len]
      exact round.next.controller
    obtain ⟨vals,result⟩ := ih next
    refine ⟨?_,?_⟩
    · simp only [List.map_cons,value,vals]
    · simpa only [List.flatten_cons,List.append_assoc] using result

theorem traversal_law (P : Image) (base : ℕ) (cap : Charge) (ts : List (Tree n)) :
    ts.mapM (traversal P base cap).law = PMF.pure (ts.map Tree.roots) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.mapM_cons,ih]
    change (PMF.pure t.roots).bind _ = _
    rw [PMF.pure_bind]
    change (PMF.pure (ts.map Tree.roots)).bind _ = _
    rw [PMF.pure_bind]
    rfl

/-- The PMF segment is obtained from the same deterministic run, including
its residual-fuel law. No restart is needed between visits. -/
theorem Execution.traverse (r : Execution P base xs ts s z k) (ready : Ready base xs ts s.mem)
    (live : s.halted = false) (installed : At P s.pc (image s.pc)) :
    let cap : Charge := ⟨budget ts,time ts xs.length s.pc⟩
    ∃ y f, k = f+3 ∧ execute P f s = PMF.pure y ∧ execute P 3 y = PMF.pure z ∧
      Traverse.Execution (traversal P base cap) ts s (PMF.pure ⟨ts.map Tree.roots,y,f⟩) ∧
      readback n y.mem = xs++(ts.map Tree.roots).flatten := by
  intro cap
  obtain ⟨y,f,len,go,exit,path⟩ :=
    r.history.traverse (cap := cap) ready r.bound (r.returned live installed).time
  have h := (flatten path ready.controller).2
  refine ⟨y,f,len,go,exit,⟨?_,?_,?_⟩,h.read⟩
  · have bound : f ≤ ts.length * cap.ticks := path.bound.2.1
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
      exact bound
    · intro x hx
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
      change y ∈ (execute P f s).support
      rw [go]; simp
    · intro N hn
      rw [PMF.pure_bind]
      change execute P N s = execute P (N-f) y
      conv_lhs => rw [← Nat.add_sub_of_le (bound.trans hn),LinftySVP.Algorithm.run_add,go,PMF.pure_bind]
  · rw [PMF.pure_map,traversal_law]
  · intro x hx
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
    exact path

#print axioms clock_mono
#print axioms History.run
#print axioms History.traverse
#print axioms flatten
#print axioms traversal_law
#print axioms Execution.traverse

end Forest
end CVPRelease.AppendRoots
