import ExactCVP.ReleaseVarianceRAMSpace

/-! # One returning state and fuel for all enclosing programs -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated uses)


structure Execution {k : ℕ} (W : Window) (L : ℕ) (P : Program) (s z : State)
    (x : Data k) (a : Bases) (H p fuel : ℕ) : Prop where
  result : Output x a H p z.mem
  count : fuel ≤ ticks k H
  pc : z.pc = s.pc + 110
  live : z.halted = false
  path : Steps W text s.mem z.mem fuel
  span : Span W L P s z fuel
  pre : PrefixIn text s.mem fuel (writes a.qs k)
  stores : WritePrefix P s fuel (writes a.qs k)
  frame : SameOutside (writes a.qs k) s.mem z.mem
  data : LocalPrefix P s.pc (s.pc+110) s fuel W.hi (W.env 110).width
  cost : ∃ states ops, PriceTrace P s z fuel states ops ∧
    z.time = s.time + ∑ j ∈ Finset.range fuel, instructionCost (states j).mem (ops j)
  time : z.time ≤ s.time + ReverseRAM.charge (addressBits (max W.hi L)) W.width (ticks k H)
  peak : z.peak ≤ max s.peak (space s.mem + extraSpace k (addressBits W.hi) (W.env 110).width)

variable {k p H fuel L : ℕ} {a : Bases} {x : Data k}
  {W : Window} {P : Program} {s z : State}

/-- The code position and following instructions are arbitrary. -/
theorem placed (l : Layout W a k H p) (h : Input x a p s.mem) (fit : x.fieldBits ≤ H)
    (live : s.halted = false) :
    ∃ z fuel, ∀ P, At P s.pc (fragment ctl (lowered text) s.pc) →
      ∀ L, s.pc+110 ≤ L → Execution W L P s z x a H p fuel := by
  obtain ⟨u, fuel, path, count, out, fr, pre⟩ := runs l h fit
  obtain ⟨z, mem, pc, running, actual⟩ := path s rfl
  rw [text_size] at pc
  subst u
  refine ⟨z, fuel, fun P code L limit => ?_⟩
  have span := actual P live code L (by rw [text_size]; exact limit)
  have wr := pre P s rfl live code
  have data := local_prefix path live code
  obtain ⟨states, ops, tr⟩ := data.trace span.run
  have peak := prefix_peak l.qsHigh l.qsEnd tr data pc wr fuel le_rfl
  rw [tr.finish] at peak
  refine ⟨out, count, pc, running live, path, span, pre, wr, fr, data,
    ⟨states, ops, tr, tr.time⟩, ?_, peak⟩
  rw [ReverseRAM.charge_unit]
  exact span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _)

theorem Execution.continue_run (e : Execution W L P s z x a H p fuel) (extra : ℕ) :
    run P (fuel+extra) s = run P extra z := by
  rw [run_add, e.span.run, PMF.pure_bind]

theorem Execution.preserved (e : Execution W L P s z x a H p fuel) (sep : Separate a k)
    (j : ℕ) (hj : j ≤ fuel) (v : State) (hv : v ∈ (run P j s).support) :
    SameOutside (writes a.qs k) s.mem v.mem ∧ Input x a p v.mem ∧
      (∀ r, 248 ≤ r → r ≤ 255 → r ≠ 254 → v.mem r = s.mem r) ∧
      (∀ r, 256 < r → (r < a.qs ∨ a.qs+2*k ≤ r) → v.mem r = s.mem r) := by
  have fr := e.stores.frame j hj v hv
  have back : SameOutside (writes a.qs k) z.mem v.mem :=
    fun i hi => (fr i hi).trans (e.frame i hi).symm
  refine ⟨fr, e.result.input.frame sep back, ?_, fun _ hi _ =>
    keep_high fr hi (by rw [mem_rg]; omega)⟩
  intro r lo hi ne
  have := sep.qsHigh
  exact fr _ (by rw [mem_writes]; omega)

theorem Execution.resources (e : Execution W L P s z x a H p fuel) (l : Layout W a k H p)
    (j : ℕ) (hj : j ≤ fuel) (v : State) (hv : v ∈ (run P j s).support) :
    let d := (W.env 110).width
    let extra := extraSpace k (addressBits W.hi) d
    (∀ i, v.mem i = s.mem i ∨ bits (v.mem i) ≤ 2*d+1) ∧
      space v.mem ≤ space s.mem + extra ∧ v.peak ≤ max s.peak (space s.mem + extra) := by
  obtain ⟨states, ops, tr, _⟩ := e.cost
  rw [tr.path j hj] at hv
  obtain rfl : v = states j := (PMF.mem_support_pure_iff _ _).mp hv
  exact ⟨prefix_words tr e.data e.pc j hj,
    prefix_space l.qsHigh l.qsEnd tr e.data e.pc e.stores j hj,
    prefix_peak l.qsHigh l.qsEnd tr e.data e.pc e.stores j hj⟩

/-- Each fetched operand, including a guard, is paid for by the actual clock sum. -/
theorem Execution.fetch_cost (e : Execution W L P s z x a H p fuel)
    {j : ℕ} (hj : j < fuel) {v : State} (hv : v ∈ (run P j s).support)
    {op : Instr} (fetch : P[v.pc]? = some op) :
    instructionCost v.mem op ≤ z.time - s.time ∧
      ∀ y ∈ operands v.mem op, bits y ≤ instructionCost v.mem op := by
  obtain ⟨states, ops, tr, cost⟩ := e.cost
  rw [tr.path j hj.le] at hv
  obtain rfl : v = states j := (PMF.mem_support_pure_iff _ _).mp hv
  obtain rfl : op = ops j := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
  constructor
  · rw [cost, Nat.add_sub_cancel_left]
    exact Finset.single_le_sum (f := fun l => instructionCost (states l).mem (ops l))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  · generalize ops j = instr
    intro y hy
    cases instr <;> simp [operands] at hy
    all_goals simp only [instructionCost, FasterSVP.RAM.Instr.cost, bits, Nat.mul_add,
      Nat.add_mul, Nat.one_mul, Nat.mul_one]
    all_goals first | (subst y; omega) | (rcases hy with rfl | rfl <;> omega)

#print axioms placed
#print axioms Execution.continue_run
#print axioms Execution.preserved
#print axioms Execution.resources
#print axioms Execution.fetch_cost

end CVPRelease.VarianceRAM
