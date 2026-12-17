import ExactCVP.ReleaseReverseRAMSpace

/-! # Arbitrary placement with charged time, precise frame and sparse peak -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated relocate_load consumed)

/-- A is the bit length of the larger of the data bound and the code
limit. B is the width parameter of the data window. -/
def charge (A B fuel : ℕ) := (1 + 3*A + Nat.pow (B+A+3) 2) * fuel

theorem charge_unit (W : Window) (L fuel : ℕ) :
    charge (addressBits (max W.hi L)) W.width fuel = W.unit L * fuel := rfl

/-- All statements apply to one fuel witness and the same return state. -/
structure Execution {d r D k w p : ℕ} (W : Window) (L : ℕ) (P : Program) (s z : State)
    (x : Problem d r D k w p) (a : Bases) (H Y fuel : ℕ) : Prop where
  result : Result x a H Y z.mem
  count : fuel ≤ ticks (15*d+r) k H Y p
  pc : z.pc = s.pc + 383
  live : z.halted = false
  span : Span W L P s z fuel
  pre : PrefixIn text s.mem fuel (writes a.vec k)
  stores : WritePrefix P s fuel (writes a.vec k)
  frame : SameOutside (writes a.vec k) s.mem z.mem
  data : LocalPrefix P s.pc s fuel W.hi (W.env 383).width
  cost : ∃ states ops, PriceTrace P s z fuel states ops ∧
    z.time = s.time + ∑ j ∈ Finset.range fuel, instructionCost (states j).mem (ops j)
  time : z.time ≤ s.time + charge (addressBits (max W.hi L)) W.width (ticks (15*d+r) k H Y p)
  peak : z.peak ≤ max s.peak (space s.mem + extraSpace k (addressBits W.hi) (W.env 383).width)

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D k w p H Y left : ℕ} {a : Bases} {W : Window} {m u : Memory}
  {x : Problem d r D k w p}

variable {P : Program} {s z : State} {L fuel : ℕ}

theorem Execution.continue_run (e : Execution W L P s z x a H Y fuel) (extra : ℕ) :
    run P (fuel+extra) s = run P extra z := by
  rw [run_add, e.span.run, PMF.pure_bind]

theorem Execution.preserved (e : Execution W L P s z x a H Y fuel)
    (b : Separate a (15*d+r) k w p) (j : ℕ) (hj : j ≤ fuel)
    (v : State) (hv : v ∈ (run P j s).support) :
    SameOutside (writes a.vec k) s.mem v.mem ∧ Static x a v.mem ∧
      (∀ l, 248 ≤ l → l ≤ 255 → l ≠ 249 → l ≠ 251 → v.mem l = s.mem l) ∧
      (∀ l, 256 < l → (l < a.vec ∨ a.vec+k ≤ l) → v.mem l = s.mem l) := by
  have fr := e.stores.frame j hj v hv
  have back : SameOutside (writes a.vec k) z.mem v.mem :=
    fun i hi => (fr i hi).trans (e.frame i hi).symm
  refine ⟨fr, e.result.toStatic.frame b back, ?_, fun l hi outside =>
    kept fr hi (by rw [mem_rg]; omega)⟩
  intro l lo hi nr nc
  apply fr
  have := b.vecHigh
  rw [writes, Finset.mem_union, mem_rg]
  rintro (hit | hit)
  · have := bank_bound hit
    omega
  · omega

theorem Execution.resources (e : Execution W L P s z x a H Y fuel)
    (b : Layout W a (15*d+r) k w p H Y) (j : ℕ) (hj : j ≤ fuel)
    (v : State) (hv : v ∈ (run P j s).support) :
    let d' := (W.env 383).width
    let extra := extraSpace k (addressBits W.hi) d'
    (∀ l, v.mem l = s.mem l ∨ bits (v.mem l) ≤ 2*d'+1) ∧
      space v.mem ≤ space s.mem + extra ∧ v.peak ≤ max s.peak (space s.mem + extra) := by
  obtain ⟨states, ops, tr, _⟩ := e.cost
  rw [tr.path j hj] at hv
  obtain rfl : v = states j := (PMF.mem_support_pure_iff _ _).mp hv
  have top := (Nat.add_le_add_left x.hk a.vec).trans b.vecEnd
  refine ⟨fun l => ?_, prefix_space b.vecHigh top tr e.data e.pc e.stores j hj,
    peak_bound b.vecHigh top tr e.data e.pc e.stores j hj⟩
  exact (prefix_words tr e.data e.pc j hj l).symm.imp_left And.left

/-- State and fuel are fixed before the enclosing program and charge
limit. The memory window may be larger than the four input regions. -/
theorem placed (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y) (h : Input x a s.mem)
    (live : s.halted = false) :
    ∃ z fuel, ∀ P, At P s.pc (fragment ctl (lowered text) s.pc) → ∀ L, s.pc+383 ≤ L →
      Execution W L P s z x a H Y fuel := by
  obtain ⟨u, fuel, path, count, out, fr, pre⟩ := runs b g h
  obtain ⟨z, mem, pc, running, actual⟩ := path s rfl
  rw [text_size] at pc
  subst u
  refine ⟨z, fuel, fun P code L limit => ?_⟩
  have span := actual P live code L (by rw [text_size]; exact limit)
  have wr := pre P s rfl live code
  have data := local_prefix path live code
  obtain ⟨states, ops, tr⟩ := data.trace span.run
  have top := (Nat.add_le_add_left x.hk a.vec).trans b.vecEnd
  have peak := peak_bound b.vecHigh top tr data pc wr fuel le_rfl
  rw [tr.finish] at peak
  refine ⟨out, count, pc, running live, span, pre, wr, fr, data,
    ⟨states, ops, tr, tr.time⟩, ?_, peak⟩
  rw [charge_unit]
  exact span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _)

theorem execution (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y)
    (h : Input x a s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ z fuel, Execution W P.length P s z x a H Y fuel := by
  obtain ⟨z, fuel, place⟩ := placed b g h live
  have lim := CenterRAM.placement_limit code (by rw [text_size]; decide)
  rw [text_size] at lim
  exact ⟨z, fuel, place P code P.length lim⟩

#print axioms charge
#print axioms execution
#print axioms Execution.resources
#print axioms Execution.preserved

end CVPRelease.ReverseRAM
