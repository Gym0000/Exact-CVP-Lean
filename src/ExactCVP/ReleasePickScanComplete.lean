import ExactCVP.ReleasePickScanPairTrace
import ExactCVP.ReleasePickScanCache

/-! # Exact paired trace and a common budget for the enclosing search -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

variable {m n i H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}
variable {entry : State}

/-- The clock and host placement apply to both scans and the final subtraction. -/
theorem pair_trace (sep : Apart d m pairWrites)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : PairInput a d p n i entry.mem) (live : entry.halted = false) :
    let lo := Pick.lowerCut xs s n i
    let hi := Pick.upperCut xs s n i
    ∃ z, (Output xs s n i z.mem ∧ PairInput a d p n i z.mem) ∧
      ∀ P, At P entry.pc (fragment ctl (lowered pair) entry.pc) →
        ∀ L, entry.pc+68 ≤ L →
          Execution (pairWindow a d p n i) pair pairWrites P entry z
            (pairSteps lo hi) (visitsCost xs s n i) L ∧
          PairSchedule P entry a d p n i lo hi := by
  intro lo hi
  obtain ⟨z, k, result, go⟩ := pair_placed sep hx hs h live
  refine ⟨z, result, fun P code L lim => ?_⟩
  have e := go P code L lim
  obtain ⟨eq, reads⟩ := pair_schedule (tight ..) le_rfl sep hx hs h live code e.path
  exact ⟨eq ▸ e, reads⟩

/-- Uniform placement theorem. The data window, price and scratch allowance
are independent of the selected index as long as it is in the search range. -/
theorem uniform_placed (hi : i ≤ Pick.count n) (sep : Apart d m pairWrites)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : PairInput a d p n i entry.mem) (live : entry.halted = false) :
    let D := pairWidth (uniformBits a p n)
    let lo := Pick.lowerCut xs s n i
    let up := Pick.upperCut xs s n i
    ∃ z, (Output xs s n i z.mem ∧ PairInput a d p n i z.mem) ∧
      ∀ P, At P entry.pc (fragment ctl (lowered pair) entry.pc) →
        ∀ L, entry.pc+68 ≤ L →
          let A := addrBits d m L
          Execution (window d m D) pair pairWrites P entry z
            (pairSteps lo up) (34+34*m) L ∧
          PairSchedule P entry a d p n i lo up ∧
          z.time ≤ entry.time + (1+3*A+(D+A+3)^2)*(34+34*m) ∧
          z.peak ≤ max entry.peak (space entry.mem + 18*(2*(D+A+2)+11)) := by
  intro D lo up
  have size : (lowered pair).size ≤ (window d m D).hi := by
    rw [pair_size]
    change 68 ≤ cells d m
    unfold cells
    omega
  obtain ⟨z, k, result, go⟩ := placed pair_checked size
    (by intro r hit; rw [mem_pair] at hit; omega) (uniform_run hi sep hx hs h) live
  refine ⟨z, result, fun P code L lim => ?_⟩
  have e := go P code L lim
  obtain ⟨eq, reads⟩ := pair_schedule (tight ..) (uniform_fit hi) sep hx hs h live code e.path
  obtain ⟨_, time, peak, _⟩ := e.budget le_rfl
  rw [pair_card] at peak
  exact ⟨eq ▸ e, reads, time, peak⟩

/-- Substituting the selected index identifies exactly the score minimized
by Pick.choose. The outer search itself is independent of this component. -/
theorem chosen_run (hn : 0 < n) (sep : Apart d m pairWrites)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : PairInput a d p n (Pick.choose xs s n) u) :
    let i := Pick.choose xs s n
    Runs (window d m (pairWidth (uniformBits a p n))) pair u (34+34*m) pairWrites
      (fun v => Output xs s n i v ∧ PairInput a d p n i v ∧
        ∀ j, 1 ≤ j → j ≤ Pick.count n → v 34 ≤ (Pick.gap xs s n j : ℤ)) := by
  intro i
  obtain ⟨_, top, least⟩ := Pick.choose_min xs s hn
  apply (uniform_run top sep hx hs h).result
  rintro v _ ⟨out, keep⟩
  refine ⟨out, keep, fun j hj high => ?_⟩
  rw [out.gap]
  exact Int.ofNat_le.mpr (least j hj high)

#print axioms pair_trace
#print axioms uniform_placed
#print axioms chosen_run

end CVPRelease.PickScan
