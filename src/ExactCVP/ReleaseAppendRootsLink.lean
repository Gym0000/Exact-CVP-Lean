import ExactCVP.ReleaseAppendRootsFrame

/-! # An actual 944-instruction peel followed by the fixed collector -/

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
open PeelRAM (answer dest routes firstFree bottom)

variable {a : Source} {B base left old pc k j q : ℕ} {xs : List (Vec a.n)}
  {m v : Mem} {P : Image} {s z y : CPU}
variable {w : CPU}

noncomputable def combinedWindow (a : Source) (B old left : ℕ) : Window :=
  ⟨258,firstFree a B,PeelRAM.width a + (window a B old left).width,by decide⟩

noncomputable def combinedWrites (a : Source) (B base : ℕ) (xs : List (Vec a.n)) :=
  PeelRAM.writes a B ∪ footprint a B base xs

/-- The peel's own actual-count budget includes the input rows and
depth. The extra work for appending is charged separately. -/
noncomputable def peelTicks (a : Source) (B : ℕ) :=
  (2*a.u + (answer a B).length + a.j + 1) * PeelRAM.rowRate a.n a.j a.table.pathBits

noncomputable def combinedTime (a : Source) (B old left pc : ℕ) :=
  PeelRAM.priceCap a B pc * peelTicks a B + timeBound a B old left (pc+944)

/-- k is the physical peel clock. The same intermediate state w gives
the output, the entry memory, and the location of the collector. -/
structure Linked (P : Image) (a : Source) (B base left : ℕ) (xs : List (Vec a.n))
    (s w z : CPU) (k : ℕ) : Prop where
  peel : PeelRAM.Physical P a B s w k
  ready : Controller base (left+1) xs w.mem
  site : At P w.pc (code w.pc)
  collector : Physical P a B base left xs w z
  path : ExactRun (combinedWindow a B xs.length left) combined s.mem z.mem
    (k+ticks (words a B)) (combinedWrites a B base xs)
  returned : Groups.Returned (combinedWindow a B xs.length left) (s.pc+964) P s combined
    (peelTicks a B+ticks (words a B)) (combinedWrites a B base xs)
    (Result a B base left xs w.mem) z (k+ticks (words a B))
  paid : RouteKeysRAM.Paid P s z (k+ticks (words a B))

/-- Use the supplied placed peel specification at the caller's own PC. -/
theorem link (valid : Valid a) (high : 258 ≤ a.p) (input : LayerInit.Input a s.mem)
    (quota : s.mem 116 = (B : ℤ)) (c : Controller base (left+1) xs s.mem)
    (h : RoomFor a B base xs) (live : s.halted = false)
    (installed : At P s.pc (combinedCode s.pc)) :
    ∃ w z k, Linked P a B base left xs s w z k := by
  obtain ⟨first,next⟩ := sites installed
  obtain ⟨w,k,peel,_⟩ := PeelRAM.spec valid high input quota live first
  have atNext : At P w.pc (code w.pc) := by
    rw [show w.pc = s.pc+944 from peel.returned.pc]
    exact next
  have ready := after_peel peel valid high c h.prior
  obtain ⟨z,copy⟩ := placed peel.returned.value ready h peel.returned.live atNext
  let W := combinedWindow a B xs.length left
  have leftPath := PeelRAM.widen (W := W) peel.exactPath le_rfl (Nat.le_add_right ..)
  have rightPath := PeelRAM.widen (W := W) copy.trace.toExactRun le_rfl (Nat.le_add_left ..)
  have path := LayerJoin.append leftPath rightPath
  have go := LayerJoin.follow peel.returned.span.run copy.returned.span.run
  have time : k + ticks (words a B) ≤ peelTicks a B + ticks (words a B) :=
    Nat.add_le_add_right peel.ticks_actual _
  have done := PeelRAM.certify (Q := Result a B base left xs w.mem) path go live installed
    (L := s.pc+964) le_rfl time copy.returned.value
  exact ⟨w,z,k,peel,ready,atNext,copy,path,done,RouteKeysRAM.paid_of_run go done.live⟩

namespace Linked

variable (r : Linked P a B base left xs s w z k)
include r

theorem runs :
    Runs (combinedWindow a B xs.length left) combined s.mem (k+ticks (words a B))
      (combinedWrites a B base xs) (fun v => v = z.mem ∧ PeelRAM.Output a B w.mem ∧
        Result a B base left xs w.mem v) :=
  r.path.runs ⟨rfl,r.peel.returned.value,r.returned.value⟩

theorem time : z.time ≤ s.time + combinedTime a B xs.length left s.pc := by
  have first : w.time ≤ s.time + PeelRAM.priceCap a B s.pc * peelTicks a B :=
    PeelRAM.time_actual r.peel
  have tail := r.collector.time
  rw [show w.pc = s.pc+944 from r.peel.returned.pc] at tail
  rw [combinedTime,← Nat.add_assoc]
  exact tail.trans (Nat.add_le_add_right first _)

theorem resources : LayerInit.Resources P s (k+ticks (words a B))
    (combinedTime a B xs.length left s.pc) :=
  LayerInit.resources r.returned.span.run r.time

theorem saved (hj : j ≤ k + ticks (words a B)) (hy : y ∈ (execute P j s).support) :
    SameOutside (combinedWrites a B base xs) s.mem y.mem :=
  r.returned.writes.frame j hj y hy

/-- High memory is modified only in the actual append slice and the
peel's own arena. This protects the gap and all older output words. -/
theorem high (h : RoomFor a B base xs) (hj : j ≤ k + ticks (words a B))
    (hy : y ∈ (execute P j s).support) (l : 256 < q)
    (apart : q < cursor base xs ∨ (cursor base (xs++answer a B) ≤ q ∧ q < a.p) ∨
      firstFree a B ≤ q) : y.mem q = s.mem q := by
  have start := h.prior
  have stop := h.endPtr
  have free := PeelRAM.ptr_le a B
  apply r.saved hj hy
  rw [combinedWrites,Finset.mem_union,not_or]
  refine ⟨fun hit => ?_,?_⟩
  · have := PeelRAM.writes_high l hit
    omega
  · rw [cursor_append] at apart stop
    rw [footprint,mem_writes,words]
    omega

theorem earlier (c : Controller base (left+1) xs s.mem) (h : RoomFor a B base xs)
    (hj : j ≤ k+ticks (words a B)) (hy : y ∈ (execute P j s).support) :
    WordsAt y.mem base (cw xs) := by
  intro i
  have hi := c.high
  have lt := i.isLt.trans_le (cw_size xs).le
  exact (r.high h hj hy (by omega) (.inl (Nat.add_lt_add_left lt base))).trans (c.words i)

theorem fixed (valid : Valid a) (hp : 258 ≤ a.p)
    (hj : j ≤ k+ticks (words a B)) (hy : y ∈ (execute P j s).support)
    (hq : PeelRAM.fixed q) (len : q ≠ 117) (rem : q ≠ 119) : y.mem q = s.mem q := by
  have hi : 256 < cursor base xs := r.ready.high.trans_le (Nat.le_add_right ..)
  apply r.saved hj hy
  rw [combinedWrites,Finset.mem_union,not_or]
  refine ⟨PeelRAM.writes_fixed valid hp hq,?_⟩
  rw [footprint,mem_writes]
  unfold PeelRAM.fixed at hq
  omega

theorem resident (valid : Valid a) (input : LayerInit.Input a s.mem)
    (reserve : Below a (cursor base (xs++answer a B)))
    (hj : j ≤ k+ticks (words a B)) (hy : y ∈ (execute P j s).support) :
    LayerJoin.Resident a.table y.mem := by
  apply PeelRAM.resident_transfer input.resident
  intro i hi
  exact r.high reserve.room hj hy (valid.source hi).1
    (.inr (.inl ⟨reserve.source i hi,(valid.source hi).2⟩))

theorem output (reserve : Below a (cursor base (xs++answer a B))) : PeelRAM.Output a B z.mem :=
  (r.collector.retains r.peel.returned.value reserve le_rfl
    (y := z) (by rw [r.collector.returned.span.run]; simp)).1

end Linked

/-- A memory-only composition rule. The intermediate witness still comes
from the actual program, and the budget uses the actual number emitted. -/
theorem combined_run (valid : Valid a) (high : 258 ≤ a.p) (input : LayerInit.Input a m)
    (quota : m 116 = (B : ℤ)) (c : Controller base (left+1) xs m)
    (h : RoomFor a B base xs) :
    Runs (combinedWindow a B xs.length left) combined m (peelTicks a B+ticks (words a B))
      (combinedWrites a B base xs)
      (fun v => ∃ u, PeelRAM.Output a B u ∧ Controller base (left+1) xs u ∧
        Result a B base left xs u v) := by
  let s : CPU := { pc := 0, mem := m, time := 0, peak := 0, halted := false }
  obtain ⟨w,z,k,r⟩ := link (s := s) valid high input quota c h rfl (At.self (combinedCode 0))
  exact ⟨z.mem,_,r.path.steps,r.returned.bound,
    ⟨w.mem,r.peel.returned.value,r.ready,r.returned.value⟩,r.path.frame,r.path.writes⟩

#print axioms Linked.saved
#print axioms link
#print axioms Linked.runs
#print axioms Linked.time
#print axioms Linked.resources
#print axioms Linked.high
#print axioms Linked.earlier
#print axioms Linked.fixed
#print axioms Linked.resident
#print axioms Linked.output
#print axioms combined_run

end CVPRelease.AppendRoots
