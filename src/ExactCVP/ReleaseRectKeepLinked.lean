import ExactCVP.ReleaseRectKeepCoupling

/-! # Arbitrary continuations and observation with a real final halt -/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

open LinftySVP.Algorithm (run_add run_one step_halt run_halted peak_le_initial_plus_twice_elapsed)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}

theorem fixed (pc : ℕ) :
    fragment ctl (lowered enterText) pc = enterCode ∧
    fragment ctl (lowered leaveText) pc = leaveCode :=
  ⟨WalkAdvance.block_fixed enterOps pc 0, WalkAdvance.block_fixed leaveOps pc 0⟩

private theorem save_clean (rs : List Spill.Reg) (k : ℕ) :
    coinFree (lowered (block (Spill.ops .save ptr k rs ++ advance))) = true := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => exact ih (k+1)

theorem clean : coinFree (lowered enterText) = true ∧ coinFree (lowered leaveText) = true :=
  ⟨save_clean regs 0, Spill.deterministic .restore ptr regs⟩

/-- At a live return the host can immediately continue, including when
the next instruction would overwrite a protected word. -/
theorem linked (before after : Program) (pc : s.pc = before.length)
    (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (r : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s) :
    let H := before ++ program before.length Z ++ after
    ∃ ν, Tagged H Z T plan K p C D R h s ν ∧
      (∀ y ∈ ν.support, H[y.state.pc]? = after[0]?) ∧
      ∀ N ≥ ticks plan K p n a b c d (rowWidth C R h) s.pc Z.length,
        run H N s = ν.bind (fun y => run H (N-y.ticks) y.state) := by
  intro H
  have site : Guest.Placed H s.pc (program s.pc Z) := by
    rw [pc]
    exact Dock.placed_between before (program before.length Z) after
  obtain ⟨ν, e⟩ := execute_tagged fit calls rate r live well site
  refine ⟨ν, e, ?_, e.toComplete.physical.resume⟩
  intro y hy
  rw [(e.toComplete.result y hy).pc, pc, ← List.length_append]
  unfold H
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]

def closedProgram (Z : Program) : Program := program 0 Z ++ [.halt]

theorem Complete.halt (e : Complete H Z T plan K p C D R h s ν)
    (stop : H[s.pc+(program s.pc Z).length]? = some .halt)
    {fuel : ℕ} (enough : bill plan K Z s.pc p C D R h (width s.mem) ≤ fuel) :
    run H fuel s = ν.map Rectangle.halted := by
  have le := e.charge.1.trans enough
  rw [e.physical.resume fuel (Nat.le_of_succ_le le), PMF.map]
  apply Flow.bind_on
  intro y hy
  have out := e.result y hy
  have fetch : H[y.state.pc]? = some .halt := by rw [out.pc]; exact stop
  have bounded := e.physical.bounded y hy
  rw [show fuel-y.ticks = 1+(fuel-y.ticks-1) by omega, run_add, run_one,
    step_halt _ _ out.live fetch, PMF.pure_bind]
  exact run_halted _ _ _ rfl

/-- A fixed observation horizon suffices to read the joint result from
the halted RAM, without proof labels or an externally given row address. -/
theorem closed (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (r : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s) (base : s.pc = 0) :
    let J := R.input C h
    let S := J.search (Nat.two_pow_pos (exponent n))
    let cap := bill plan K Z s.pc p C D R h (width s.mem)
    ∀ N ≥ cap,
      let μ := run (closedProgram Z) N s
      μ.map (fun z => (z.mem 210, observe n z.mem)) =
        (S.outcomes Z T).map (fun xs =>
          (tag J xs, Rectangle.indices (S.choose xs), R.decode h (S.choose xs))) ∧
      ∀ z ∈ μ.support, z.halted = true ∧ z.time ≤ s.time + cap ∧
        z.peak ≤ s.peak + 2*cap ∧ z.mem 257 = s.mem 257 ∧
        (∀ j, 134 ≤ j → j < 200 → z.mem j = s.mem j) ∧
        (∀ j, 265 ≤ j → j < p.free → z.mem j = s.mem j) ∧
        z.mem 214 = ((p.free+66 : ℕ) : ℤ) ∧ Candidate n (coeffWidth D R h + 2) (read n z.mem) z.mem := by
  intro J S cap N enough μ
  have pl : Guest.Placed (closedProgram Z) s.pc (program s.pc Z) := by
    rw [base]
    exact Dock.placed_between [] (program 0 Z) [.halt]
  have stop : (closedProgram Z)[s.pc+(program s.pc Z).length]? = some .halt := by
    rw [base, Nat.zero_add, closedProgram, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨ν, e⟩ := execute_tagged fit calls rate r live well pl
  have run_eq : μ = ν.map Rectangle.halted := e.toComplete.halt stop enough
  constructor
  · rw [run_eq, PMF.map_comp]
    exact e.observed
  intro z hz
  have peak := peak_le_initial_plus_twice_elapsed (closedProgram Z) N s z well hz
  rw [run_eq] at hz
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  have out := e.toComplete.result y hy
  have cost : (Rectangle.halted y).time ≤ s.time + cap := e.toComplete.charge.2 y hy
  refine ⟨rfl, cost, peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.sub_le_iff_le_add'.mpr cost)) _), out.gap, out.bank, out.old, out.answer, ?_⟩
  change Candidate _ _ (read n y.state.mem) y.state.mem
  rw [out.read_eq]
  exact out.candidate

#print axioms closedProgram
#print axioms fixed
#print axioms clean
#print axioms linked
#print axioms Complete.halt
#print axioms closed

end CVPRelease.RectKeep

