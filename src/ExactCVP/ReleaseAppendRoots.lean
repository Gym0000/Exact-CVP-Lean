import ExactCVP.ReleasePeelRAM
import ExactCVP.ReleaseTraverse
import ExactCVP.ReleaseForestBound
import ExactCVP.ReleaseAppendRootsBoundaryTests

/-!
# Chronological root collection in fixed RAM text

* `program` is the returning 20-instruction collector. The caller supplies
  `PeelRAM.Output` and `Controller`. The latter contains the old words and
  registers 117 (count), 118 (base) and 119 (remaining trees). The argument
  `left` is the count after this call, so 119 initially contains `left+1`.
  `RoomFor` asks only that the actual append end by the initial free pointer.
  `Below` additionally separates the output from the occupied input cells.
* `run`, `spec` and `Physical.cursors` expose the composable judgement,
  placed execution and order of publication. `order` and `Physical.read_bounds`
  account for all indirect accesses. `Physical.branch` covers an immediately
  following caller jump on 119. The collector preserves all direct cells
  except 20–24, 117, 119 and compiler control 256.
* `combined` contains a single copy of the peel followed by the collector.
  `link` uses `PeelRAM.spec` at the actual site. `peel_spec` and `online_spec`
  give the exact list and simultaneous machine guarantees. `peel_prefix`
  protects the old list and registers 116–119 throughout the peel.
* `Forest.loop` is an optional fixed caller. The ten words of each
  `Forest.description` are stored in chronological order immediately before
  the output base. The caller reads these words and reuses the same peel
  and append sites. `Forest.spec`, `Forest.Execution.guard` and
  `Forest.Execution.traverse` give the whole run, every intermediate
  flattening, and a coupled traversal with its residual-fuel law.
  `Forest.Layout.from_quota` permits reservation before the answers are known.
  `Forest.Execution.online` specializes the flattening to original records.
* The collector uses exactly `13 + 8 * (count * n)` ticks. The extra time
  bound in `time_formula` uses only the actual count, n and bit widths.
  `Physical.live_price` also gives a price directly from the live registers.
  `Forest.budget_eq` separates the sum of peel costs, per-tree overhead
  and total number of copied words.

Compile the ReleaseAppendRoots sources in this order, using the suffixes
Code, Steps, Loop, Rows, Output, Placed, Frame, Link, Reader, Prepare,
Invariant, Budget, Visit, Walk, Breakpoints, Traverse, Boundary, Examples,
Tests, Online, BoundaryTests, then this entry.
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

/-- The live suffix, with no assumption on the previous contents of
any unfilled slot, scratch register, or compiler control cell. -/
theorem spec (o : PeelRAM.Output a B s.mem) (c : Controller base (left+1) xs s.mem)
    (h : RoomFor a B base xs) (live : s.halted = false) (installed : At P s.pc (code s.pc)) :
    let ys := answer a B
    let t := ys.length*a.n
    let dst := base+xs.length*a.n
    ∃ z : CPU, Physical P a B base left xs s z ∧
      execute P (ticks t) s = PMF.pure z ∧ z.pc = s.pc+20 ∧ z.halted = false ∧
      z.mem 117 = s.mem 117 + s.mem 212 ∧ z.mem 118 = s.mem 118 ∧
      z.mem 119 = s.mem 119 - 1 ∧ (0 < z.mem 119 ↔ 0 < left) ∧
      z.mem 110 = s.mem 110 ∧ z.mem 115 = s.mem 115 ∧
      z.mem 116 = s.mem 116 ∧ z.mem 212 = s.mem 212 ∧
      z.mem 23 = ((dst+t : ℕ) : ℤ) ∧ readback a.n z.mem = xs++ys ∧
      WordsAt z.mem base (cw xs) ∧ WordsAt z.mem dst (cw ys) ∧
      WordsAt z.mem base (cw (xs++ys)) ∧ Edge.TableAt z.mem base (xs++ys).get ∧
      (∀ i : Fin ys.length, ∀ j : Fin a.n, z.mem (dst+i.val*a.n+j.val) = ys.get i j) ∧
      Runs (window a B xs.length left) program s.mem (ticks t) (writes dst t)
        (fun v => v = z.mem ∧ Result a B base left xs s.mem v) ∧
      PrefixIn program s.mem (ticks t) (writes dst t) ∧ SameOutside (writes dst t) s.mem z.mem ∧
      WritePrefix P s (ticks t) (writes dst t) ∧
      (∀ j ≤ ticks t, ∀ u ∈ (execute P j s).support, ∀ q > 256,
        (q < dst ∨ dst+t ≤ q) → u.mem q = s.mem q) ∧
      Chunks.Follows P s (schedule (s.mem 110).toNat dst t s.mem) ∧
      RouteKeysRAM.Paid P s z (ticks t) ∧ ticks t = 8*t+13 ∧
      z.time ≤ s.time + charge ys.length a.n a.table.coeffBits xs.length left
        (PeelRAM.address a B s.pc) ∧
      LayerInit.Resources P s (ticks t) (timeBound a B xs.length left s.pc) := by
  intro ys t dst
  obtain ⟨z,r⟩ := placed o c h live installed
  have ret := r.returned
  have out := ret.value
  obtain ⟨add,sub⟩ := out.debit c o.count
  exact ⟨z,r,ret.span.run,ret.pc,ret.live,add,out.controller.ptr.trans c.ptr.symm,sub,
    out.controller.branch.1,out.fromReg.trans o.base.symm,out.free.trans o.free.symm,
    out.quota.trans o.total.symm,out.actual.trans o.count.symm,out.copied.live.dst,
    out.controller.read,out.prior,out.fresh,out.controller.words,out.controller.table,
    (PeelRAM.words_iff ..).mp out.fresh,r.runs,ret.prefixIn,ret.frame,ret.writes,
    fun _ hj _ hu _ hi sep => outside (r.saved hj hu) hi sep,
    by rw [o.base,Int.toNat_natCast]; exact r.observed,r.paid,ticks_eq _,r.time,r.resources⟩

/-- One chronological peel and one collector in the same host.
The returned controller is ready for the next tree or the final exit. -/
theorem peel_spec (valid : Valid a) (high : 258 ≤ a.p) (input : LayerInit.Input a s.mem)
    (quota : s.mem 116 = (B : ℤ)) (c : Controller base (left+1) xs s.mem)
    (reserve : Below a (cursor base (xs++answer a B)))
    (live : s.halted = false) (installed : At P s.pc (combinedCode s.pc)) :
    let ys := Peel.go a.M (Shear.order a.d a.m) a.N B a.j
      (List.ofFn fun i => (a.R i,a.X i))
    ∃ w z k, Linked P a B base left xs s w z k ∧
      execute P k s = PMF.pure w ∧ PeelRAM.Output a B w.mem ∧ w.pc = s.pc+944 ∧
      execute P (ticks (ys.length*a.n)) w = PMF.pure z ∧
      execute P (k+ticks (ys.length*a.n)) s = PMF.pure z ∧ z.pc = s.pc+964 ∧
      z.halted = false ∧ PeelRAM.Output a B z.mem ∧ ys.length ≤ B ∧
      z.mem 117 = ((xs.length+ys.length : ℕ) : ℤ) ∧ z.mem 118 = (base : ℤ) ∧
      z.mem 119 = (left : ℤ) ∧ z.mem 116 = (B : ℤ) ∧ z.mem 212 = (ys.length : ℤ) ∧
      z.mem 115 = (firstFree a B : ℤ) ∧ readback a.n z.mem = xs++ys ∧
      WordsAt z.mem base (cw xs) ∧ WordsAt z.mem (cursor base xs) (cw ys) ∧
      (∀ j ≤ k, ∀ u ∈ (execute P j s).support,
        Controller base (left+1) xs u.mem ∧ ∀ q, 116 ≤ q → q < 120 → u.mem q = s.mem q) ∧
      (∀ j ≤ k+ticks (ys.length*a.n), ∀ u ∈ (execute P j s).support,
        WordsAt u.mem base (cw xs) ∧ LayerJoin.Resident a.table u.mem) ∧
      Runs (combinedWindow a B xs.length left) combined s.mem (k+ticks (ys.length*a.n))
        (combinedWrites a B base xs) (fun v => v = z.mem ∧ PeelRAM.Output a B w.mem ∧
          Result a B base left xs w.mem v) ∧
      PrefixIn combined s.mem (k+ticks (ys.length*a.n)) (combinedWrites a B base xs) ∧
      SameOutside (combinedWrites a B base xs) s.mem z.mem ∧
      RouteKeysRAM.Paid P s z (k+ticks (ys.length*a.n)) ∧
      z.time ≤ w.time + timeBound a B xs.length left w.pc ∧
      z.time ≤ s.time + combinedTime a B xs.length left s.pc ∧
      LayerInit.Resources P s (k+ticks (ys.length*a.n)) (combinedTime a B xs.length left s.pc) := by
  intro ys
  obtain ⟨w,z,k,r⟩ := link valid high input quota c reserve.room live installed
  have ret := r.returned
  have out := ret.value
  exact ⟨w,z,k,r,r.peel.returned.span.run,r.peel.returned.value,r.peel.returned.pc,
    r.collector.returned.span.run,ret.span.run,ret.pc,ret.live,r.output reserve,
    PeelRAM.answer_le ..,out.copied.stored,out.controller.ptr,out.controller.remaining,
    out.quota,out.actual,out.free,out.controller.read,out.prior,out.fresh,
    fun _ hj _ hu => peel_prefix r.peel valid high c reserve.room.prior hj hu,
    fun _ hj _ hu => ⟨r.earlier c reserve.room hj hu,r.resident valid input reserve hj hu⟩,
    r.runs,r.path.writes,r.path.frame,r.paid,r.collector.time,r.time,r.resources⟩

namespace Forest

/-- A complete forest in one physical loop. Descriptors and occupied
inputs are read-only. All unfilled output and scratch memory is arbitrary. -/
theorem spec {n floor : ℕ} {prior : List (Vec n)} {ts : List (Tree n)}
    (layout : Layout floor base prior ts) (ready : Ready base prior ts s.mem)
    (live : s.halted = false) (installed : At P s.pc (image s.pc)) :
    let ys := (ts.map Tree.roots).flatten
    ∃ z k, Execution P base prior ts s z k ∧ execute P k s = PMF.pure z ∧
      z.pc = s.pc+993 ∧ z.halted = false ∧
      z.mem 117 = ((prior.length+ys.length : ℕ) : ℤ) ∧ z.mem 118 = (base : ℤ) ∧ z.mem 119 = 0 ∧
      readback n z.mem = prior++ys ∧ WordsAt z.mem base (cw (prior++ys)) ∧
      WordsAt z.mem (cursor base prior) (cw ys) ∧
      Runs (envelope ts prior.length) loop s.mem (budget ts) (touched base ts prior.length)
        (fun v => v = z.mem ∧ Controller base 0 (prior++ys) v) ∧
      SameOutside (touched base ts prior.length) s.mem z.mem ∧
      PrefixIn loop s.mem k (touched base ts prior.length) ∧
      WritePrefix P s k (touched base ts prior.length) ∧
      (∀ j ≤ k, ∀ u ∈ (execute P j s).support, WordsAt u.mem base (cw prior) ∧
        ∀ t ∈ ts, LayerJoin.Resident t.source.table u.mem) ∧
      RouteKeysRAM.Paid P s z k ∧ k ≤ budget ts ∧
      z.time ≤ s.time + time ts prior.length s.pc ∧
      LayerInit.Resources P s k (time ts prior.length s.pc) := by
  intro ys
  obtain ⟨z,k,r⟩ := walk layout ready live installed
  have done := r.returned live installed
  have count := r.result.stored
  rw [List.length_append] at count
  have out := r.result.words
  rw [show cw (prior++roots ts) = cw prior ++ cw (roots ts) from List.flatMap_append] at out
  have suffix := (split_words out).2
  rw [cw_size] at suffix
  refine ⟨z,k,r,r.run,done.pc,done.live,count,r.result.ptr,r.result.remaining,r.result.read,
    r.result.words,suffix,r.runs,r.path.frame,r.path.writes,done.writes,?_,
    RouteKeysRAM.paid_of_run r.run done.live,r.bound,done.time,LayerInit.resources r.run done.time⟩
  intro j hj u hu
  have saved := r.saved layout ready live installed hj hu
  exact ⟨saved.2.1,saved.2.2.1⟩

end Forest

#print axioms readback
#print axioms ticks
#print axioms charge
#print axioms program
#print axioms code
#print axioms combined
#print axioms combinedCode
#print axioms Forest.prepare
#print axioms Forest.body
#print axioms Forest.loop
#print axioms Forest.image
#print axioms clean
#print axioms combined_clean
#print axioms Forest.clean
#print axioms order
#print axioms run
#print axioms Physical.cursors
#print axioms Physical.read_bounds
#print axioms Physical.no_words
#print axioms Physical.branch
#print axioms Physical.retains
#print axioms time_formula
#print axioms Physical.live_price
#print axioms spec
#print axioms combined_run
#print axioms peel_prefix
#print axioms link
#print axioms peel_spec
#print axioms online_spec
#print axioms Forest.run
#print axioms Forest.budget_eq
#print axioms Forest.Execution.guard
#print axioms Forest.Execution.traverse
#print axioms Forest.Execution.online
#print axioms Forest.spec
#print axioms Tests.two_trees
#print axioms Tests.online_run
#print axioms Tests.zero_quota
#print axioms Tests.empty_table
#print axioms Tests.zero_stride
#print axioms Tests.no_trees

end CVPRelease.AppendRoots
