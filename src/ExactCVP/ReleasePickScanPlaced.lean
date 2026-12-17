import ExactCVP.ReleasePickScanTrace

/-! # Real instruction costs and space at every prefix in the host -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LinftySVP.Algorithm (init deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at)
open VarianceRAM (checked checked_fetch valid valid_step transferReg LocalPrefix)

def extra (registers width : ℕ) := registers * (2*width+1+10)

theorem scan_card : scanWrites.card = 10 := by decide
theorem pair_card : pairWrites.card = 18 := by decide

/-- A single returning run, including the actual instruction prices, all
intermediate word bounds, the prefix frame and the exact return address. -/
structure Execution (W : Window) (t : Text) (E : Finset ℕ) (P : Program) (s z : State)
    (fuel ticks L : ℕ) : Prop where
  count : fuel ≤ ticks
  pc : z.pc = s.pc + (lowered t).size
  live : z.halted = false
  path : Steps W t s.mem z.mem fuel
  span : Span W L P s z fuel
  pre : PrefixIn t s.mem fuel E
  stores : WritePrefix P s fuel E
  frame : SameOutside E s.mem z.mem
  data : LocalPrefix P s.pc (s.pc+(lowered t).size) s fuel W.hi (W.env 0).width
  cost : ∃ states ops, PriceTrace P s z fuel states ops ∧
    z.time = s.time + ∑ j ∈ Finset.range fuel, instructionCost (states j).mem (ops j)
  time : z.time ≤ s.time + ReverseRAM.charge (addressBits (max W.hi L)) W.width ticks
  resources : ∀ j ≤ fuel, ∀ v ∈ (run P j s).support,
    (∀ r, v.mem r = s.mem r ∨ bits (v.mem r) ≤ 2*(W.env 0).width+1) ∧
    space v.mem ≤ space s.mem + extra E.card (W.env 0).width ∧
    v.peak ≤ max s.peak (space s.mem + extra E.card (W.env 0).width)

variable {W : Window} {t : Text} {E : Finset ℕ} {P : Program} {s z : State}
  {fuel ticks L : ℕ} {post : Memory → Prop}

theorem placed (ok : checked (image t) = true) (size : (lowered t).size ≤ W.hi)
    (regs : ∀ r ∈ E, r ≤ 256) (h : Runs W t s.mem ticks E post)
    (live : s.halted = false) :
    ∃ z fuel, post z.mem ∧ ∀ P, At P s.pc (fragment ctl (lowered t) s.pc) →
      ∀ L, s.pc+(lowered t).size ≤ L → Execution W t E P s z fuel ticks L := by
  obtain ⟨u, k, path, hk, out, fr, pre⟩ := h
  obtain ⟨z, mem, pc, running, go⟩ := path s rfl
  subst u
  refine ⟨z, k, out, fun P code L limit => ?_⟩
  have span := go P live code L limit
  have wr := pre P s rfl live code
  have data := local_prefix ok path live code
  have eq : (W.env (lowered t).size).width = (W.env 0).width := by
    simp [Window.env, max_eq_left size]
  rw [eq] at data
  obtain ⟨q, ops, tr⟩ := data.trace span.run
  refine ⟨hk, pc, running live, path, span, pre, wr, fr, data,
    ⟨q, ops, tr, tr.time⟩, ?_, ?_⟩
  · rw [ReverseRAM.charge_unit]
    exact span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)
  have bound (j : ℕ) (hj : j ≤ k) :
      space (q j).mem ≤ space s.mem + extra E.card (W.env 0).width := by
    apply ExpLoop.space_changes
    intro r
    by_cases hit : r ∈ E
    · rcases VarianceRAM.prefix_words tr data pc j hj r with same | small
      · exact .inl same
      · exact .inr ⟨hit, Nat.size_le_size (regs _ hit), small⟩
    · exact .inl (wr.frame j hj _ (tr.support hj) r hit)
  intro j hj v hv
  rw [tr.path j hj] at hv
  obtain rfl : v = q j := (PMF.mem_support_pure_iff _ _).mp hv
  refine ⟨VarianceRAM.prefix_words tr data pc j hj, bound j hj, ?_⟩
  clear hv
  induction j with
  | zero => rw [tr.start]; exact le_max_left ..
  | succ j ih =>
    have here := bound (j+1) hj
    rw [tr.next j hj] at here ⊢
    exact max_le (ih (by omega)) (here.trans (le_max_right ..))

theorem Execution.continue_run (e : Execution W t E P s z fuel ticks L) (k : ℕ) :
    run P (fuel+k) s = run P k z := by
  rw [run_add, e.span.run, PMF.pure_bind]

theorem Execution.peak (e : Execution W t E P s z fuel ticks L) :
    z.peak ≤ max s.peak (space s.mem + extra E.card (W.env 0).width) := by
  apply (e.resources fuel le_rfl z _).2.2
  rw [e.span.run]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

/-- No prefix of the call reaches the continuation early. -/
theorem Execution.inside (e : Execution W t E P s z fuel ticks L)
    {j : ℕ} (hj : j < fuel) {v : State} (hv : v ∈ (run P j s).support) :
    v.halted = false ∧ s.pc ≤ v.pc ∧ v.pc < z.pc := by
  obtain ⟨live, lo, hi, _⟩ := e.data j hj v hv
  exact ⟨live, lo, hi.trans_eq e.pc.symm⟩

theorem Execution.preserved (e : Execution W t E P s z fuel ticks L)
    {j : ℕ} (hj : j ≤ fuel) {v : State} (hv : v ∈ (run P j s).support) :
    SameOutside E s.mem v.mem := e.stores.frame j hj v hv

#print axioms extra
#print axioms placed
#print axioms Execution.continue_run
#print axioms Execution.peak
#print axioms Execution.inside
#print axioms Execution.preserved

end CVPRelease.PickScan
