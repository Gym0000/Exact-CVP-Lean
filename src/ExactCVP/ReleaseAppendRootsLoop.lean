import ExactCVP.ReleaseAppendRootsSteps

/-!
# Copying the occupied interval

The source snapshot in the invariant is the caller's actual memory.
A smaller per-step frame protects the already copied prefix, while the
loop frame excludes both controller counters.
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

variable {W : Window} {m v u : Mem} {src dst t n base old count left j : ℕ}

def loopWrites (dst t : ℕ) := scratch ∪ rg dst t

theorem mem_loop {q : ℕ} :
    q ∈ loopWrites dst t ↔ (20 ≤ q ∧ q < 25 ∨ q = 256) ∨ dst ≤ q ∧ q < dst+t := by
  simp only [loopWrites,scratch,Finset.mem_union,mem_rg,Finset.mem_singleton]

theorem Slice.room (h : Slice W src dst t) : 256 < W.hi := by
  obtain ⟨_,_,_⟩ := h
  omega

theorem Slice.source (h : Slice W src dst t) (i : ℕ) : src+i ∉ loopWrites dst t := by
  obtain ⟨_,_,_⟩ := h
  rw [mem_loop]
  omega

/-- No condition on any part of the destination beyond the copied prefix. -/
structure Stream (src dst t : ℕ) (m : Mem) (left : ℕ) (v : Mem) : Prop where
  live : Live left (src+(t-left)) (dst+(t-left)) v
  source : ∀ i < t, v (src+i) = m (src+i)
  copied : ∀ i < t-left, v (dst+i) = m (src+i)

theorem Stream.control (h : Slice W src dst t) (s : Stream src dst t m j v) :
    Stream src dst t m j (v.update ctl 1) := by
  have eq : ctl = 256 := rfl
  have lo := h.high
  have sep := h.before
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp [eq,Finsupp.update_apply,s.live.one,s.live.count,s.live.src,s.live.dst]
  · intro i hi
    simp [eq,Finsupp.update_apply,show src+i ≠ 256 by omega,s.source i hi]
  · intro i hi
    simp [eq,Finsupp.update_apply,show dst+i ≠ 256 by omega,s.copied i hi]

theorem Stream.step (h : Slice W src dst t) (fit : Edge.RegionFits m src t W.width)
    (k : Fin t) (s : Stream src dst t m (k.val+1) v) :
    ∃ u, Trace W (block moveOps) v u 5 (loopWrites dst t) (roundLog src dst m k) ∧
      Stream src dst t m k.val u := by
  let i := (forward k).val
  have index : t-(k.val+1) = i := rfl
  have next : t-k.val = i+1 := by omega
  have lt : i < t := (forward k).isLt
  have lo := h.high
  have sep := h.before
  have last := h.last
  have live : Live (k.val+1) (src+i) (dst+i) v := s.live
  obtain ⟨u,move,after,put⟩ := move_exact live (by omega) (by omega : src+i < W.hi)
    (by omega) (by omega) (s.source i lt) (fit i lt)
  have sub : insert (dst+i) (rg 21 4) ⊆ loopWrites dst t := by
    intro q hq
    rw [Finset.mem_insert,mem_rg] at hq
    rw [mem_loop]
    omega
  have path := move.enlarge sub
  refine ⟨u,path,?_,fun r hr => (path.frame _ (h.source r)).trans (s.source r hr),?_⟩
  · rw [next,← Nat.add_assoc,← Nat.add_assoc]
    exact after
  · intro r hr
    by_cases e : r = i
    · subst r
      exact put
    · exact (move.frame _ (by rw [Finset.mem_insert,mem_rg]; omega)).trans
        (s.copied r (by omega))

theorem loop_exact (h : Slice W src dst t) (fit : Edge.RegionFits m src t W.width)
    (start : Stream src dst t m t v) :
    ∃ u, Trace W copyLoop v u (t*(5+3)+3) (loopWrites dst t)
        (loopLog (n := t) (roundLog src dst m) t le_rfl) ∧ Stream src dst t m 0 u ∧ u ctl = 1 := by
  have last := h.last
  exact Trace.countdown (reg := r[21]) (I := Stream src dst t m)
    h.room (by rw [mem_loop,show ctl = 256 from rfl]; omega) (by omega)
    (fun _ => rfl) (fun _ _ s => s.live.count) (fun _ _ s => s.control h)
    (fun k _ s => s.step h fit k) start

/-- Return registers include both one-past-end cursors. -/
structure Copied (src dst t old count left : ℕ) (m u : Mem) : Prop where
  live : Live 0 (src+t) (dst+t) u
  stored : u 117 = ((old+count : ℕ) : ℤ)
  pending : u 119 = (left : ℤ)
  words : ∀ i < t, u (dst+i) = m (src+i)
  control : u ctl = 1

theorem close_keep (h : Slice W src dst t) (s : Stream src dst t m 0 v) (ctrl : v ctl = 1)
    (fr : SameOutside {117,119} v u) (newLen : u 117 = ((old+count : ℕ) : ℤ))
    (remain : u 119 = (left : ℤ)) : Copied src dst t old count left m u := by
  have lo := h.high
  exact ⟨⟨(fr 20 (by decide)).trans s.live.one,(fr 21 (by decide)).trans s.live.count,
    (fr 22 (by decide)).trans s.live.src,(fr 23 (by decide)).trans s.live.dst⟩,
    newLen,remain,fun i hi => (fr _ (by rw [Finset.mem_insert,Finset.mem_singleton]; omega)).trans
      (s.copied i hi),(fr _ (by decide)).trans ctrl⟩

/-- Expose the two intermediate states without widening the upper
write bound to include the two final controller updates. -/
theorem stream_exact (a : Args n src count base old left m) (h : Room W n src count base old left)
    (fit : Edge.RegionFits m src (count*n) W.width) :
    let dst := base+old*n
    let t := count*n
    ∃ v w, Trace W (block startOps) m v 8 (loopWrites dst t) (List.replicate 8 none) ∧
      Live t src dst v ∧
      Trace W copyLoop v w (t*(5+3)+3) (loopWrites dst t)
        (loopLog (n := t) (roundLog src dst m) t le_rfl) ∧ Stream src dst t m 0 w ∧ w ctl = 1 := by
  intro dst t
  have space : Slice W src dst t := h.space
  obtain ⟨v,init,live⟩ := start_exact a h
  have startSub : rg 20 4 ⊆ loopWrites dst t := by
    intro q hq
    rw [mem_rg] at hq
    rw [mem_loop]
    omega
  have beginCopy := init.enlarge startSub
  have start : Stream src dst t m t v := by
    refine ⟨?_,fun i _ => beginCopy.frame _ (space.source i),fun _ hi => by omega⟩
    simpa only [Nat.sub_self,Nat.add_zero] using live
  obtain ⟨w,loop,done,ctrl⟩ := loop_exact space fit start
  exact ⟨v,w,beginCopy,live,loop,done,ctrl⟩

/-- Full trace without using a logical table model, a packed-route
hypothesis, a positive stride, or a particular caller placement. -/
theorem trace_exact (a : Args n src count base old left m) (h : Room W n src count base old left)
    (fit : Edge.RegionFits m src (count*n) W.width) :
    let dst := base+old*n
    let t := count*n
    ∃ u, Trace W program m u (ticks t) (writes dst t) (schedule src dst t m) ∧
      Copied src dst t old count left m u := by
  intro dst t
  have space : Slice W src dst t := h.space
  have lo := space.high
  obtain ⟨v,w,beginCopy,_,loop,done,ctrl⟩ := stream_exact a h fit
  have frame := beginCopy.frame.trans loop.frame
  obtain ⟨u,close,newLen,remain⟩ := close_exact space.room h.rows h.stored h.pending done.live.one
    ((frame 117 (by rw [mem_loop]; omega)).trans a.stored)
    ((frame 212 (by rw [mem_loop]; omega)).trans a.actual)
    ((frame 119 (by rw [mem_loop]; omega)).trans a.pending)
  have sub : loopWrites dst t ⊆ writes dst t := by
    intro q hq
    rw [mem_loop] at hq
    rw [mem_writes]
    omega
  have last : ({117,119} : Finset ℕ) ⊆ writes dst t := by
    intro q hq
    rw [Finset.mem_insert,Finset.mem_singleton] at hq
    rw [mem_writes]
    omega
  exact ⟨u,(beginCopy.enlarge sub).seq ((loop.enlarge sub).seq (close.enlarge last)),
    close_keep space done ctrl close.frame newLen remain⟩

#print axioms mem_loop
#print axioms Slice.room
#print axioms Slice.source
#print axioms Stream.control
#print axioms close_keep
#print axioms Stream.step
#print axioms loop_exact
#print axioms stream_exact
#print axioms trace_exact

end CVPRelease.AppendRoots
