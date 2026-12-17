import ExactCVP.ReleaseRectSetupMemory

/-! # Handoff for the independent representative lists -/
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

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
variable {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ} {ν : PMF (Exit (Answer a b c n))}

/-- The true dimensions are the counts of the independently kept rows
and the length of the other list. These lists specify the input order. -/
def rectangle (C : Twice.Cleared d n) (h : Coeff n) (ps : List (Pair n))
    (ys : List (Coeff n)) (hp : 0 < ps.length) (hy : 0 < ys.length) :=
  C.rectangle h ps ys (RecoverRows.keep_pos (C.midRow h) hp)
    (RecoverRows.keep_pos C.diffRow hp) hy

theorem execute_pairs (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (A : Basis d n) (t t₁ t₂ : Fin d → ℚ) (h : Coeff n)
    (ps : List (Pair n)) (ys : List (Coeff n)) (hp : 0 < ps.length) (hy : 0 < ys.length)
    (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (program s.pc Z)) :
    let C := prepare A t t₁ t₂
    let R := rectangle C h ps ys hp hy
    ∀ {D : RecoverRows.Arrays n (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length q},
      Raw p C D R h s.mem →
      ∃ ν, Complete H Z T plan K p C D R h s ν ∧
        ν.map (fun y => some (RecoverRows.read p.decoder n y.state.mem)) =
          pairsLaw A h t t₁ t₂ (Nat.two_pow_pos (exponent n)) ps ys Z T := by
  intro C R D raw
  obtain ⟨u, setup, next⟩ := handoff raw live well here
  obtain ⟨μ, part, law⟩ := RecoverRows.execute_pairs fit calls rate A t t₁ t₂ h ps ys hp hy
    next setup.ready
  refine ⟨_, prepend well setup part, ?_⟩
  rw [PMF.map_comp]
  exact law

/-- Only physical table agreements and scalar ports are required. The
clock and constants are derived from the decision guarantee. The observed
vector is read at the old frontier in the original host. -/
theorem launch_pairs (fit : Fits plan ρ δ) (solver : Spec.Triangle Z δ)
    (A : Basis d n) (t t₁ t₂ : Fin d → ℚ) (h : Coeff n)
    (ps : List (Pair n)) (ys : List (Coeff n)) (hp : 0 < ps.length) (hy : 0 < ys.length)
    (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (program s.pc Z)) :
    let C := prepare A t t₁ t₂
    let R := rectangle C h ps ys hp hy
    ∃ (T : ℕ → ℕ) (K : ℕ), Signed.Calls Z T ∧ 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) ∧
      ∀ (input : Physical p q C R h s.mem),
        ∃ ν, Complete H Z T plan K p C input.data R h s ν ∧
          ν.map (fun y => some (Edge.rowView y.state.mem p.free n)) =
            pairsLaw A h t t₁ t₂ (Nat.two_pow_pos (exponent n)) ps ys Z T ∧
          ∀ y ∈ ν.support, Result Z p C input.data R h s y := by
  intro C R
  obtain ⟨τ, k, hk, rate, calls⟩ := Signed.calls_of_triangle Z solver
  refine ⟨τ, k, calls, hk, rate, ?_⟩
  intro input
  obtain ⟨μ, part, law⟩ := execute_pairs fit calls rate A t t₁ t₂ h ps ys hp hy live well here
    input.raw
  exact ⟨μ, part, law, part.result⟩

/-- The non-optional coefficient distribution for any prepared tables. -/
theorem Complete.words {A : Basis d n} {u u₁ u₂ : Fin d → ℚ}
    (e : Complete H Z T plan K p (prepare A u u₁ u₂) D R h s ν) :
    ν.map (fun y => Edge.rowView y.state.mem p.free n) =
      R.law h A u u₁ u₂ (Nat.two_pow_pos (exponent n)) Z T := by
  obtain ⟨_, _, _, part, rfl⟩ := e.traced
  rw [PMF.map_comp]
  exact part.words

#print axioms execute_pairs
#print axioms launch_pairs
#print axioms Complete.words

end CVPRelease.RectSetup
