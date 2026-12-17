import ExactCVP.ReleaseLeafPortsPlaced

/-! # Direct fall-through into the 565-instruction producer -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open CVPRelease.Flow (Exit Segment)
open LeafBatch (Row area Trace Route)

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

theorem placement (code : At P pc (combinedImage pc)) :
    At P pc (image pc) ∧ At P (pc+35) (LeafBatch.image (pc+35)) :=
  ⟨code.first,code.second⟩

/-- The preparatory registers all belong to the volatile low bank. -/
theorem writes_subset (J : LeafBatch.Job d r D c) : writes ⊆ area J 0 J.k := by
  intro j hj
  rw [mem_writes] at hj
  exact LeafBatch.low_area (by omega) (by omega)

def time (q : Request d r D c) (a : Bases) (k pc : ℕ) :=
  fee (budget q a k pc) + (job q a k pc).time

def fuel (q : Request d r D c) (a : Bases) (k pc : ℕ) :=
  ticks (mass q) + (job q a k pc).ticks

theorem batch_polynomial (hq : 0 < q.Q) (a : Bases) (k pc : ℕ) :
    let J := job q a k pc
    fuel q a k pc ≤ 29+7*(2*q.xs.length.size + q.nOrig^3 + 3) +
      (k+1) * (LeafBatch.tickFactor * J.R^5) ∧
    time q a k pc ≤ fee (budget q a k pc) + (k+1) * (LeafBatch.timeFactor * J.R^21) := by
  intro J
  obtain ⟨t,f,steps,cost⟩ := J.polynomial
  exact ⟨Nat.add_le_add (polynomial hq a k pc).1 (t.trans steps),
    Nat.add_le_add_left (f.trans cost) _⟩

/-- A supported outcome of the entire text, with elapsed ticks measured
from the original entry. All charges and changes follow this stopped path. -/
structure Result (q : Request d r D c) (a : Bases) (k : ℕ) (P : Program)
    (s : State) (x : Exit (List (Row (15*d+r)))) : Prop where
  pc : x.state.pc = s.pc+600
  live : x.state.halted = false
  length : x.value.length = k
  header : LeafBatch.Header (dest q a) k (15*d+r) x.state.mem
  data : WordsAt x.state.mem (dest q a) (x.value.flatMap vw)
  cursor : x.state.mem 219 = ((dest q a + k*(15*d+r) : ℕ) : ℤ)
  ready : EndLeaf.FreshInput q (bases q a) a.mat (dest q a + k*(15*d+r)) x.state.mem
  steps : x.ticks ≤ fuel q a k s.pc
  clock : x.state.time ≤ s.time + time q a k s.pc
  route : Route P s.pc (s.pc+600) (area (job q a k s.pc) 0 k) s x.state x.ticks

variable {x : Exit (List (Row (15*d+r)))}

/-- Join the two physical paths. There is no synthetic jump or resampling
at the boundary. -/
theorem result (e : Execution q a k P s z)
    (hist : LeafBatch.History (job q a k s.pc) P z x)
    (steps : x.ticks ≤ (job q a k s.pc).ticks) :
    Result q a k P s (Exit.after (ticks (mass q)) x) := by
  let J := job q a k s.pc
  have r := hist.result (e.layout.batch k s.pc)
  have eq := e.call.exit_pc
  have clock : x.state.time ≤ s.time + time q a k s.pc := by
    rw [time,← Nat.add_assoc]
    exact r.clock.trans (Nat.add_le_add_right e.call.paid.cost _)
  refine ⟨r.pc,r.live,r.length,r.ready.header,r.data.words_zero,r.ready.input.destPtr,
    r.ready.input,Nat.add_le_add_left steps _,clock,?_⟩
  have head : Route P s.pc (s.pc+600) (area J 0 k) s z (ticks (mass q)) :=
    (Route.charged e.call.paid).mono le_rfl (by omega) (writes_subset J)
  exact head.seq (hist.route.mono (Nat.le_add_right ..) le_rfl (Finset.Subset.refl _))

/-- The paid prologue and the producer form one resumable law, also
observable from the actual memory without an external tape label. -/
theorem producer (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (b : Layout q a) (h : Input q a k s.mem)
    (live : s.halted = false) (code : At P s.pc (combinedImage s.pc)) :
    ∃ z μ, Execution q a k P s z ∧ LeafBatch.Batch (job q a k s.pc) P z μ ∧
      let ν := μ.map (Exit.after (ticks (mass q)))
      Segment P s (fuel q a k s.pc) ν ∧
      ν.map Exit.value = LeafBatch.joint q k ∧
      ν.map (fun x => LeafBatch.read (15*d+r) x.state.mem) = LeafBatch.joint q k ∧
      ∀ x ∈ ν.support, Result q a k P s x := by
  obtain ⟨start,next⟩ := placement code
  obtain ⟨z,e⟩ := placed hq b h live start
  have call : At P z.pc (LeafBatch.image z.pc) := by rw [e.call.exit_pc]; exact next
  obtain ⟨μ,prod,seg,law,_⟩ := LeafBatch.producer (b.valid full hq hn k s.pc)
    e.ready e.call.exit_pc e.call.paid.live call
  refine ⟨z,μ,e,prod,seg.prepend e.call.paid.returned,?_,?_,?_⟩
  · rw [PMF.map_comp]
    exact prod.distribution
  · rw [PMF.map_comp]
    exact law
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact result e (prod.path x hx) (seg.bounded x hx)

#print axioms placement
#print axioms batch_polynomial
#print axioms producer

end CVPRelease.LeafPorts
