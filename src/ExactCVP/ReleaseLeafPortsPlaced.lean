import ExactCVP.ReleaseLeafPortsInput

/-! # The live return into a batch, with all prefix and time guarantees -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

/-- Substituting the series bound removes the dependence on the loaded
integer. The length of the child list and the mark count enter only in bits. -/
def budget (q : Request d r D c) (a : Bases) (k pc : ℕ) :=
  2*a.free.size + (15*d+r).size + c.size + 3*q.nOrig.size + (stride q).size +
    k.size + 2*q.xs.length.size + q.nOrig^3 + pc.size + 23

theorem radius_le (hq : 0 < q.Q) (a : Bases) (k pc : ℕ) :
    (params q a k).radius (mass q) pc ≤ budget q a k pc := by
  have ht : (mass q).size ≤ 2*q.xs.length.size + q.nOrig^3 + 4 :=
    (q.base.leaf.size_bounds (q.base.variance_pos hq)).1
  simp only [Params.radius,Params.width,params,budget]
  omega

theorem polynomial (hq : 0 < q.Q) (a : Bases) (k pc : ℕ) :
    let W := (params q a k).W (mass q)
    let B := budget q a k pc
    ticks (mass q) ≤ 29+7*(2*q.xs.length.size + q.nOrig^3 + 3) ∧
    (W.env (pc+35)).width ≤ B ∧ W.unit (pc+35) * ticks (mass q) ≤ fee B := by
  have ht : Nat.clog 2 (mass q) ≤ 2*q.xs.length.size + q.nOrig^3 + 3 :=
    (q.base.leaf.size_bounds (q.base.variance_pos hq)).2
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _,
    (Params.polynomial (mass_pos hq) (radius_le hq a k pc)).2⟩

/-- A placed execution of the deterministic text in the supplied host. -/
structure Execution (q : Request d r D c) (a : Bases) (k : ℕ)
    (P : Program) (s z : State) : Prop where
  layout : Layout q a
  input : Input q a k s.mem
  call : (params q a k).Execution (mass q) (budget q a k s.pc) P s z
  ready : (job q a k s.pc).Input z.mem

theorem placed (hq : 0 < q.Q) (b : Layout q a) (h : Input q a k s.mem)
    (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    ∃ z, Execution q a k P s z := by
  obtain ⟨z,e⟩ := Params.placed (b.fit k) q.pos (mass_pos hq) h.regs h.arrays.shared.cumulative
    (radius_le hq a k s.pc) live code
  exact ⟨z,b,h,e,ready (h.frame b e.paid.frame).arrays e.out _⟩

theorem Execution.during (e : Execution q a k P s z) {i : ℕ} {v : State}
    (hi : i ≤ ticks (mass q)) (hv : v ∈ (run P i s).support) :
    SameOutside writes s.mem v.mem ∧ Input q a k v.mem ∧
    (∀ j, 256 < j → v.mem j = s.mem j) := by
  have f := e.call.paid.during hi hv
  exact ⟨f,e.input.frame e.layout f,fun j hj => f j (high_out hj)⟩

theorem Execution.ports (e : Execution q a k P s z) :
    let n := 15*d+r
    let p := q.nOrig^3
    let f := (p+2) * Nat.clog 2 (mass q)
    let t := c * stride q
    q.reader.count = f+t ∧
    z.mem 204 = (mass q : ℤ) ∧ z.mem 21 = (Nat.clog 2 (mass q) : ℤ) ∧
    z.mem 20 = (f : ℤ) ∧ z.mem 22 = (t : ℤ) ∧
    z.mem 253 = ((a.free+f : ℕ) : ℤ) ∧ z.mem 254 = (stride q : ℤ) ∧ z.mem 255 = (p : ℤ) ∧
    TapeRAM.Args z.mem a.free q.reader.count ∧ PickRow.Arrays q.base.leaf (bases q a) z.mem ∧
    z.mem 250 = ((a.free+q.reader.count : ℕ) : ℤ) ∧ z.mem 218 = (a.mat : ℤ) ∧
    z.mem 219 = ((a.free+q.reader.count+n : ℕ) : ℤ) ∧ z.mem 100 = (k : ℤ) := by
  have out := e.call.out
  have vec := out.vec
  rw [Params.vec, length_eq] at vec
  exact ⟨count_eq q,out.mass,out.clog,out.front,out.back,out.reverse,out.regs.stride,out.precision,
    e.ready.leaf.draw,e.ready.leaf.arrays,vec,out.mat,e.ready.leaf.destPtr,out.count⟩

theorem Execution.physical (e : Execution q a k P s z) :
    let n := ticks (mass q)
    let B := budget q a k s.pc
    run P n s = PMF.pure z ∧ z.pc = s.pc+35 ∧ z.halted = false ∧
    PrefixIn text s.mem n writes ∧ SameOutside writes s.mem z.mem ∧
    WritePrefix P s n writes ∧ PrefixBounds P s n a.free B ∧
    TapeRAM.PrefixSafe P s n (fee B) writes ∧
    Ticket.Executed P writes s n [(a.sums+(q.xs.length-1),(mass q : ℤ))] ∧
    (∀ i < n, ∀ v ∈ (run P i s).support, s.pc ≤ v.pc ∧ v.pc < z.pc) ∧
    (∃ states ops, GaussRAM.PriceTrace P s z n states ops ∧
      z.time = s.time + ∑ i ∈ Finset.range n, instructionCost (states i).mem (ops i)) ∧
    z.time ≤ s.time + fee B ∧ z.peak ≤ max s.peak (space s.mem + 2*fee B) ∧
    ∀ extra, run P (n+extra) s = run P extra z := by
  have f := e.call.paid
  obtain ⟨bounds,safe,first⟩ := e.call.prefix
  exact ⟨f.returned,e.call.exit_pc,f.live,f.written,f.frame,f.stores,bounds,safe,
    e.call.observed,first,f.trace,f.cost,f.peak,f.resume⟩

#print axioms polynomial
#print axioms placed
#print axioms Execution.during
#print axioms Execution.ports
#print axioms Execution.physical

end CVPRelease.LeafPorts
