import ExactCVP.ReleaseRectSetupPairs

/-! # Observing the original coefficient vector after a real halt -/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open CVP.Parameters (Schedule Fits)
open CVPRelease.Flow
open RecoverRows (Answer)
open LinftySVP.Algorithm (peak_le_initial_plus_twice_elapsed)

open Twice (Pair keepRows prepare pairsLaw)
open Spec (Coeff Basis)

open LinftySVP.Algorithm (run_add run_one step_halt run_halted)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
variable {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ} {ν : PMF (Exit (Answer a b c n))}

def closedProgram (Z : Program) : Program := program 0 Z ++ [.halt]

/-- A single observation limit for time and fuel, including the halt. -/
def limit (plan : Schedule) (K : ℕ) (Z : Program) (pc : ℕ) (p : Bank)
    (C : Twice.Cleared d n) (D : RecoverRows.Arrays n a b q) (R : Twice.Tables n a b c)
    (h : Coeff n) :=
  bill plan K p n a b c d q (rowWidth C R h) (coeffWidth D R h) pc Z

theorem Complete.halt (e : Complete H Z T plan K p C D R h s ν)
    (stop : H[s.pc+(program s.pc Z).length]? = some .halt) {fuel : ℕ}
    (enough : limit plan K Z s.pc p C D R h ≤ fuel) :
    run H fuel s = ν.map Rectangle.halted := by
  have le := e.charge.1.trans enough
  rw [e.physical.resume fuel (Nat.le_of_succ_le le), PMF.map]
  apply Flow.bind_on
  intro y hy
  have out := e.result y hy
  have fetch : H[y.state.pc]? = some .halt := by rw [out.pc]; exact stop
  have time := Nat.lt_of_le_of_lt (e.physical.bounded y hy) le
  rw [show fuel-y.ticks = 1+(fuel-y.ticks-1) by omega, run_add, run_one,
    step_halt _ _ out.live fetch, PMF.pure_bind]
  exact run_halted _ _ _ rfl

structure Closed (p : Bank) (C : Twice.Cleared d n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Coeff n) (Z : Program) (s : State)
    (cap : ℕ) (μ : PMF State) : Prop where
  valid : ∀ u ∈ μ.support, u.halted = true ∧ u.time ≤ s.time + cap ∧
    u.peak ≤ s.peak + 2*cap ∧
    ∃ y, Result Z p C D R h s y ∧ u = Rectangle.halted y

theorem Complete.closed (e : Complete H Z T plan K p C D R h s ν)
    (well : WellFormed s) (stop : H[s.pc+(program s.pc Z).length]? = some .halt) {fuel : ℕ}
    (enough : limit plan K Z s.pc p C D R h ≤ fuel) :
    Closed p C D R h Z s (limit plan K Z s.pc p C D R h) (run H fuel s) := by
  constructor
  intro u hu
  have peak := peak_le_initial_plus_twice_elapsed H _ s u well hu
  rw [e.halt stop enough] at hu
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  have cost : (Rectangle.halted y).time ≤ s.time + limit plan K Z s.pc p C D R h :=
    ((Nat.add_le_add_right (e.paid y hy).1 1).trans_eq (Nat.add_assoc ..)).trans
      (Nat.add_le_add_left e.charge.2 _)
  exact ⟨rfl, cost, peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.sub_le_iff_le_add'.mpr cost)) _), y, e.result y hy, rfl⟩

theorem closed_site (Z : Program) (base : s.pc = 0) :
    Guest.Placed (closedProgram Z) s.pc (program s.pc Z) ∧
      (closedProgram Z)[s.pc+(program s.pc Z).length]? = some .halt := by
  rw [base, Nat.zero_add, closedProgram]
  constructor
  · intro j hj
    rw [Nat.zero_add, List.getElem?_append_left hj]
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

/-- The only code argument is the decision program. The bound is an
external observation fuel. No solver clock register is required. -/
theorem closed_pairs (fit : Fits plan ρ δ) (solver : Spec.Triangle Z δ)
    (A : Basis d n) (t t₁ t₂ : Fin d → ℚ) (h : Coeff n)
    (ps : List (Pair n)) (ys : List (Coeff n)) (hp : 0 < ps.length) (hy : 0 < ys.length)
    (live : s.halted = false) (well : WellFormed s) (base : s.pc = 0) :
    let C := prepare A t t₁ t₂
    let R := rectangle C h ps ys hp hy
    ∃ (T : ℕ → ℕ) (K : ℕ), Signed.Calls Z T ∧ 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) ∧
      ∀ (input : Physical p q C R h s.mem),
        let cap := limit plan K Z s.pc p C input.data R h
        ∀ fuel ≥ cap,
          Closed p C input.data R h Z s cap (run (closedProgram Z) fuel s) ∧
          (run (closedProgram Z) fuel s).map (fun u => some (Edge.rowView u.mem p.free n)) =
            pairsLaw A h t t₁ t₂ (Nat.two_pow_pos (exponent n)) ps ys Z T := by
  intro C R
  obtain ⟨here, stop⟩ := closed_site Z base
  obtain ⟨τ, k, calls, pos, rate, invoke⟩ :=
    launch_pairs (p := p) (q := q) fit solver A t t₁ t₂ h ps ys hp hy live well here
  refine ⟨τ, k, calls, pos, rate, ?_⟩
  intro input cap fuel enough
  obtain ⟨μ, part, law, _⟩ := invoke input
  refine ⟨part.closed well stop enough, ?_⟩
  rw [part.halt stop enough, PMF.map_comp]
  exact law

#print axioms closedProgram
#print axioms Complete.halt
#print axioms Complete.closed
#print axioms closed_pairs

end CVPRelease.RectSetup
