import ExactCVP.ReleaseWarmClearAuto

/-! # Explicit budgets for the full sampled image -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

open WarmTargets (Bases)
open TapeRAM (Tape unitPrice)

theorem sampled_ticks (m n b : ℕ) :
    sampledTicks m n b =
      2 + (8*n+8 + (m*(78+16*n + 12*((1+n*(b+2)+1) + ((n+1)*(b+2)+1))) + 3)) +
        (13*n + 122*(m*n+m) + 145) := by
  rw [sampledTicks, TapeRAM.tape_ticks, WarmTargets.ticks_eq, WarmTargets.width_eq, ticks_eq]
  rfl

/-- Common upper bound for the sampler, normalized targets and clearing.
A is a bit length. It is shared across all three relocated components. -/
def sampledBudget (m n b A : ℕ) :=
  unitPrice (width m n b) A * (2 + ticks m n) +
    (TapeRAM.tapeCost n A + WarmTargets.time m n b A)

theorem sampled_budget_eq (m n b A : ℕ) :
    sampledBudget m n b A =
      (1 + 3*A + ((m*n+m+1)*((n+1)*(b+2)+1)+A+3)^2) *
        (2+(13*n+122*(m*n+m)+145)) +
      ((1 + 3*A + (n+A+3)^2) * (8*n+8) +
        (1 + 3*A + ((n+1)*(b+2)+1+A+3)^2) *
          (m*(78+16*n+12*((1+n*(b+2)+1)+((n+1)*(b+2)+1)))+3)) := by
  rw [sampledBudget, width, WarmTargets.width_eq, ticks_eq, WarmTargets.time_eq]
  rfl

theorem sampled_budget {W : Window} {d : Bases} {f m n : ℕ}
    (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f) (b L : ℕ) :
    sampledCost d f m n b W.hi L ≤ sampledBudget m n b (addresses f m n L) := by
  have top : f ≤ limit f m n := by rw [limit_eq]; omega
  have addr (i : ℕ) (le : i ≤ limit f m n) :
      addressBits (max i L) ≤ addresses f m n L :=
    (Nat.size_le_size (max_le_max le (Nat.le_add_right L 293))).trans (address_bound f m n L)
  have tape := addr _ (place.tape.high.trans (alloc.trans top))
  have base := addr _ (alloc.trans top)
  have endp := addr _ le_rfl
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (TapeRAM.unitPrice_mono endp))
    (Nat.add_le_add (Nat.mul_le_mul_right _ (TapeRAM.unitPrice_mono tape))
      (Nat.mul_le_mul_right _ (TapeRAM.unitPrice_mono base)))

variable {W : Window} {d : Bases} {f m n b : ℕ} {P : Program} {x : State}
  {B : Basis m n} {t : Fin m → ℚ} {μ : PMF (Flow.Exit (Tape n))}

theorem Sampled.resources (h : Sampled P x W.hi f b d B t μ)
    (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f) (e : Flow.Exit (Tape n))
    (he : e ∈ μ.support) :
    let costCap := sampledBudget m n b (addresses f m n P.length)
    e.ticks ≤ sampledTicks m n b ∧ e.state.time ≤ x.time + costCap ∧
      e.state.peak ≤ TapeRAM.baseline x + 2*costCap ∧
      LinftySVP.Algorithm.space e.state.mem ≤ TapeRAM.baseline x + 2*costCap := by
  intro costCap
  obtain ⟨_, _, _, _, time, _⟩ := h.exits e he
  have cost := time.trans (Nat.add_le_add_left (sampled_budget place alloc b P.length) _)
  have growth := TapeRAM.run_growth (h.segment.physical e he)
  have cap : TapeRAM.baseline e.state ≤ TapeRAM.baseline x + 2*costCap := by omega
  exact ⟨h.segment.bounded e he, cost, (le_max_left ..).trans cap, (le_max_right ..).trans cap⟩

#print axioms sampled_ticks
#print axioms sampled_budget_eq
#print axioms Sampled.resources

end CVPRelease.WarmClear
