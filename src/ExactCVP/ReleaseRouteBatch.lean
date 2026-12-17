import ExactCVP.ReleaseRouteTape
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleasePeelRAM
import ExactCVP.ReleaseRouteBatchPrefix
import ExactCVP.ReleaseRouteBatchTests

/-!
# Random route production and chronological peeling

The fixed `program` runs in any image at any PC. Registers 100 through 105
contain d, m, j, u, src, mat. Register 113 is the first free word p and
116 is the quota B. No other registers are inputs. `Valid` and `Input`
describe the two high arrays of the caller, which need only agree where
they overlap. The binary shear uses one word for each entry.

* `sites` locates setup, tape generation, register transfer and list decoding
  at offsets 0, 21, 36 and 41. The live handoff is at offset 88.
* `spec` combines the physical law, the joint segments, the entire frame
  and the consumer interface. `Physical.runs` exposes the deterministic
  Runs judgments on the two sides of the random TapeRAM call.
* `readback_law` identifies the distribution using only count and base
  registers and data loaded from the returned state. `Physical.joint`
  observes the same call together with the original tagged tape.
* `ticks_eq`, `cost_le` and `time_formula` give an explicit polynomial
  per row at logarithmic address width. `Physical.resources` covers
  intermediate states even for an initially understated peak.
* `online_spec` includes the actual peel in a single placed fragment.
  `Online.resume` continues the caller with each branch's remaining fuel.
  `Online.time_actual` charges the actual output length. The uniform
  bound uses the supplied quota. `Online.peel_runs` and `Online.peel_prefix`
  provide the memory contract and resources through each realized exit.

Compile the ReleaseRouteBatch files in the order Code, Setup, Rows, Frame,
Decode, Run, Law, Cost, Online, Segment, Prefix, Boundary, Fixture, Tests, then
this entry.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

variable {a : Batch} {P : Image} {s z : CPU} {out : a.Tape → CPU}

/-- A supported return determines its tape uniquely, even if multiple
observations of just the coefficients coincide. -/
theorem Physical.identify (r : Physical P s a out) (hz : z ∈ (execute P (ticks a) s).support) :
    ∃! t, out t = z := by
  rw [r.law] at hz
  obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  refine ⟨t,rfl,?_⟩
  intro w eq
  funext i
  have h := (r.handoff w).tape i
  rw [eq,(r.handoff t).tape i] at h
  cases hw : w i <;> cases ht : t i <;> first | rfl | simp [hw,ht,Pilot.B.tag] at h

/-- The law is pointwise in the incoming machine state. No independence
or distributional hypothesis on the rows or matrix is used. -/
theorem spec (h : Valid a) (e : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (code s.pc)) :
    ∃ out : a.Tape → CPU, Physical P s a out ∧
      execute P (ticks a) s = (CVP.Poisson.uniform a.Tape).map out ∧
      Flow.Segment P s (ticks a) (TapeRAM.exits (CVP.Poisson.uniform a.Tape) out (ticks a)) ∧
      Flow.Segment P s (ticks a) (routeExits a out) ∧
      (execute P (ticks a) s).map (fun v => readback v.mem) = routeLaw a ∧
      PrefixIn program s.mem (ticks a) (writes a) ∧ WritePrefix P s (ticks a) (writes a) ∧
      TapeRAM.PrefixSafe P s (ticks a) (timeBound a P.length) (writes a) ∧
      (∀ i ≤ ticks a, ∀ v ∈ (execute P i s).support, ∀ q, 256 < q →
        (q < a.p ∨ a.free ≤ q) → v.mem q = s.mem q) ∧
      ∀ t, (out t).pc = s.pc+88 ∧ (out t).halted = false ∧
        Handoff a t (out t).mem ∧ LayerInit.Valid (a.source t) ∧
        LayerInit.Input (a.source t) (out t).mem ∧ (out t).mem 116 = (a.B : ℤ) ∧
        (out t).mem 106 = (a.paths : ℤ) ∧ (out t).mem 113 = (a.free : ℤ) ∧
        (out t).mem 114 = (a.N : ℤ) ∧ readback (out t).mem = (a.records t).map RouteWord.route ∧
        SameOutside (writes a) s.mem (out t).mem ∧
        (out t).time ≤ s.time + (a.u+1)*timeRate a.j (address a P.length) := by
  obtain ⟨out,r⟩ := placed h e live installed
  refine ⟨out,r,r.law,r.segment,r.route_segment,r.readback_law,prefixIn h e,r.call.writes,
    r.resources,fun _ hi _ hv => r.preserve hi hv,?_⟩
  intro t
  have entry := r.handoff t
  exact ⟨r.call.pc t,r.call.live t,entry,entry.valid,entry.input,entry.quota,entry.paths,
    entry.free,entry.groups,entry.read,r.frame t,r.time t⟩

/-- Joint readback of the original paths and the capped chronological
result on the very same physical branch. The second segment starts
exactly at the producer's live return. -/
theorem online_spec (h : Valid a) (e : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (onlineCode s.pc)) :
    ∃ out final duration, Online P s a out final duration ∧
      Flow.Segment P s a.onlineTicks (onlineExits a final duration) ∧
      (onlineExits a final duration).map (fun x =>
        (List.ofFn (fun i : Fin a.u => (x.state.mem (a.paths+i.val)).toNat),
          PeelRAM.readback a.n x.state.mem)) =
        (CVP.Poisson.uniform a.Tape).map (fun t =>
          ((a.records t).map RouteWord.route, a.result t)) ∧
      ∀ t, Handoff a t (out t).mem ∧ (out t).pc = s.pc+88 ∧
        execute P (duration t) (out t) = PMF.pure (final t) ∧
        (final t).pc = s.pc+1032 ∧ (final t).halted = false ∧
        PeelRAM.readback a.n (final t).mem =
          (outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) (List.ofFn (a.item t))).take a.B ∧
        (final t).mem 212 = ((a.result t).length : ℤ) ∧
        (final t).mem 204 = ((a.B-(a.result t).length : ℕ) : ℤ) ∧
        PrefixIn PeelRAM.program (out t).mem (duration t) (PeelRAM.writes (a.source t) a.B) ∧
        SameOutside (writes a ∪ PeelRAM.writes (a.source t) a.B) s.mem (final t).mem ∧
        (∀ q, 256 < q → q < a.p → (final t).mem q = s.mem q) ∧
        ticks a + duration t ≤ a.onlineTicks ∧
        (final t).time ≤ s.time + a.onlineTime P.length s.pc := by
  obtain ⟨out,final,duration,r⟩ := online_placed h e live installed
  refine ⟨out,final,duration,r,r.segment,r.joint h,?_⟩
  intro t
  have p := r.peel t
  exact ⟨r.handoff t,r.call.pc t,p.path.returned.span.run,r.exit_pc t,p.path.returned.live,
    p.value,p.count,p.left,p.path.exactPath.writes,r.frame t,
    fun _ hi lo => r.preserve t hi (.inl lo),Nat.add_le_add_left p.ticks _,r.time_le t⟩

#print axioms shapeOps
#print axioms lengthOps
#print axioms linkOps
#print axioms setup
#print axioms decode
#print axioms program
#print axioms code
#print axioms online
#print axioms onlineCode
#print axioms ticks
#print axioms timeBound
#print axioms Batch.onlineTicks
#print axioms Batch.onlineTime
#print axioms setup_runs
#print axioms decode_runs
#print axioms Physical.runs
#print axioms Physical.identify
#print axioms Physical.joint
#print axioms Physical.resources
#print axioms readback_law
#print axioms spec
#print axioms Online.resume
#print axioms Online.peel_runs
#print axioms Online.peel_prefix
#print axioms Online.time_actual
#print axioms online_spec
#print axioms empty
#print axioms zero_depth
#print axioms zero_quota
#print axioms Tests.empty_run
#print axioms Tests.deep_run
#print axioms Tests.clipped_run

end CVPRelease.RouteBatch
