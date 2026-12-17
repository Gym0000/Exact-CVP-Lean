import ExactCVP.ReleaseAppendRootsPlaced

/-!
# Reservations, live headers and all-prefix frames

The basic collector only needs the write endpoint below p. For a caller
that also wants the full peel postcondition throughout the suffix, we
express the earlier reservation using the occupied input cells. Empty
arrays do not constrain the reservation.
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
open PeelRAM (answer dest routes firstFree bottom)

variable {a : Source} {B base left old pc k j q : ℕ} {xs : List (Vec a.n)}
  {m v : Mem} {P : Image} {s z y : CPU}

/-- All original occupied input cells and the allocation start lie at
or above the exclusive end of the reservation. -/
structure Below (a : Source) (stop : ℕ) : Prop where
  free : stop ≤ a.p
  source : ∀ q ∈ RouteKeysRAM.sources a.table, stop ≤ q

variable {stop : ℕ}

theorem Below.of_bases (p : stop ≤ a.p) (x : stop ≤ a.src) (mat : stop ≤ a.mat)
    (r : stop ≤ a.paths) : Below a stop := by
  refine ⟨p,?_⟩
  intro q hq
  simp only [RouteKeysRAM.sources,Source.table,Finset.mem_union,mem_rg] at hq
  omega

theorem Below.mono (h : Below a stop) (le : q ≤ stop) : Below a q :=
  ⟨le.trans h.free,fun i hi => le.trans (h.source i hi)⟩

theorem Below.next (h : Below a stop) : Below (LayerInit.nextSource a) stop := by
  have p := h.free
  have x : a.p ≤ a.mid.newX := by simp only [Source.mid,Source.buffers,Source.table]; omega
  have r : a.mid.newX ≤ a.mid.newR := Nat.le_add_right ..
  refine ⟨by rw [PeelRAM.next_ptr]; omega,?_⟩
  intro q hq
  rcases Finset.mem_union.mp hq with first | path
  · rcases Finset.mem_union.mp first with coeff | mat
    · exact (p.trans x).trans (mem_rg.mp coeff).1
    · exact h.source q (Finset.mem_union_left _ (Finset.mem_union_right _ mat))
  · exact ((p.trans x).trans r).trans (mem_rg.mp path).1

theorem Below.descend (h : Below a stop) (i : ℕ) : Below (PeelRAM.descend a i) stop := by
  induction i generalizing a with
  | zero => exact h
  | succ i ih => exact ih h.next

theorem Below.room (h : Below a (cursor base (xs++answer a B))) : RoomFor a B base xs := by
  have endPtr := h.free
  rw [cursor_append] at endPtr
  exact endPtr

/-- At every tick of the real peel the complete controller, including
the old coefficient list, is still available. -/
theorem peel_prefix (r : PeelRAM.Physical P a B s z k) (valid : Valid a) (high : 258 ≤ a.p)
    (c : Controller base left xs s.mem) (before : cursor base xs ≤ a.p)
    (hj : j ≤ k) (hy : y ∈ (execute P j s).support) :
    Controller base left xs y.mem ∧ ∀ q, 116 ≤ q → q < 120 → y.mem q = s.mem q := by
  have keep (q : ℕ) (l : 116 ≤ q) (u : q < 120) := r.reserved valid high hj hy l u
  have hi := c.high
  exact ⟨c.keep (fun q l u => keep q (by omega) (by omega))
    (fun q l u => r.high_frame hj hy (by omega) (.inl (u.trans_le before))),keep⟩

theorem after_peel (r : PeelRAM.Physical P a B s z k) (valid : Valid a) (high : 258 ≤ a.p)
    (c : Controller base left xs s.mem) (before : cursor base xs ≤ a.p) :
    Controller base left xs z.mem :=
  (peel_prefix r valid high c before le_rfl
    (y := z) (by rw [r.returned.span.run]; simp)).1

/-- The same entry header can be reconstructed from a low frame and
agreement on the occupied part of each of its three arrays. -/
theorem keep_entry (e : PeelRAM.Entry a B m) (h : Below a stop)
    (regs : ∀ q, 100 ≤ q → q ≤ 116 → v q = m q)
    (heap : ∀ q, stop ≤ q → v q = m q) : PeelRAM.Entry a B v := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,PeelRAM.resident_transfer e.input.resident
    (fun i hi => heap i (h.source i hi))⟩,?_⟩
  all_goals rw [regs _ (by decide) (by decide)]
  exact e.input.dim
  exact e.input.cols
  exact e.input.level
  exact e.input.rows
  exact e.input.src
  exact e.input.mat
  exact e.input.paths
  exact e.input.free
  exact e.input.groups
  exact e.total

theorem keep_output (o : PeelRAM.Output a B m) (h : Below a stop)
    (regs : ∀ q, 100 ≤ q → q ≤ 212 → q ≠ 117 → q ≠ 119 → v q = m q)
    (heap : ∀ q, stop ≤ q → v q = m q) : PeelRAM.Output a B v := by
  have header := keep_entry o.header (h.descend a.j)
    (fun q l u => regs q l (by omega) (by omega) (by omega)) heap
  have same110 := regs 110 (by decide) (by decide) (by decide) (by decide)
  have same111 := regs 111 (by decide) (by decide) (by decide) (by decide)
  have same115 := regs 115 (by decide) (by decide) (by decide) (by decide)
  have same116 := regs 116 (by decide) (by decide) (by decide) (by decide)
  have same202 := regs 202 (by decide) (by decide) (by decide) (by decide)
  have same204 := regs 204 (by decide) (by decide) (by decide) (by decide)
  have same205 := regs 205 (by decide) (by decide) (by decide) (by decide)
  have same212 := regs 212 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨lo,mid,_⟩ := bounds a B
  have stopX := h.free.trans lo
  refine ⟨header,same110.trans o.base,same111.trans o.pathBase,same115.trans o.free,
    same212.trans o.count,same204.trans o.left,?_,?_,?_,same205.trans o.cursor,?_⟩
  · rw [same212,same116,same204]; exact o.debit
  · intro i
    exact (heap _ (by omega)).trans (o.words i)
  · intro i
    exact (heap _ (by omega)).trans (o.paths i)
  · rw [same202,same204]; exact o.stopped

theorem Physical.retains (r : Physical P a B base left xs s z) (o : PeelRAM.Output a B s.mem)
    (h : Below a (cursor base (xs++answer a B))) (hj : j ≤ ticks (words a B))
    (hy : y ∈ (execute P j s).support) :
    PeelRAM.Output a B y.mem ∧ WordsAt y.mem base (cw xs) := by
  have hi := r.returned.value.controller.high
  have top : 256 < cursor base (xs++answer a B) := hi.trans_le (Nat.le_add_right ..)
  refine ⟨keep_output o h (fun q l u => r.registers hj hy (by omega) (by omega))
    (fun _ ge => r.high hj hy (top.trans_le ge) (.inr ge)),?_⟩
  intro i
  have lt := Nat.add_lt_add_left (i.isLt.trans_le (cw_size xs).le) base
  have eq := r.high hj hy (by omega : 256 < base+i.val) (.inl lt)
  exact eq.trans ((outside r.returned.frame (by omega : 256 < base+i.val) (.inl lt)).symm.trans
    (r.returned.value.prior i))

#print axioms Below.of_bases
#print axioms Below.mono
#print axioms Below.room
#print axioms Below.next
#print axioms Below.descend
#print axioms peel_prefix
#print axioms after_peel
#print axioms keep_entry
#print axioms keep_output
#print axioms Physical.retains

end CVPRelease.AppendRoots
