import ExactCVP.ReleasePickLoopIntervals

/-! # The pair entry occurs exactly once for each positive candidate -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

open GaussRAM (PriceTrace)
variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

variable {entry z : State} {P : Program} {k T L t : ℕ} {q : ℕ → State} {op : ℕ → Instr}

private theorem before_guard (e : Execution W text writes P entry z (fuel xs s n) T L)
    (tr : PriceTrace P entry z (fuel xs s n) q op)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (hn : 0 < n) (sep : Apart d m writes)
    (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n entry.mem) (live : entry.halted = false)
    (ht : t < fuel xs s n) (site : (q t).pc = entry.pc+31)
    (hk : k ≤ Pick.count n) (hi : t < guardClock xs s n k+4) :
    ∃ i, i < Pick.count n ∧ t = callClock xs s n i := by
  have lt (r : ℕ) (hr : r ≤ Pick.count n) (top : t < guardClock xs s n r+4) :
      t < guardClock xs s n r := by
    obtain ⟨x, path, pc, _⟩ := guard_at (tight ..) hn sep hx hs src live code hr
    have hj : guardClock xs s n r ≤ fuel xs s n := by
      rw [guard_final]
      exact ((guard_strict xs s n).monotone hr).trans (Nat.le_add_right _ _)
    have eq := ExpLoop.same_state ((tr.path _ hj).symm.trans path)
    exact near_guard e tr code ht site ((congrArg (·.pc) eq).trans pc) top
  induction k with
  | zero =>
    have early := lt _ hk hi
    rw [guard_zero] at early
    obtain ⟨_, path, _⟩ := prepare_exact (xs := xs) (s := s)
      (room_of_layout (d := d) (a := a) (p := p) (tight ..)) src sep
    have inside := local_prefix (show VarianceRAM.checked (CenterRAM.image prepare) = true from rfl)
      path live code.first
    have range := (inside t early _ (tr.support ht.le)).2.2.1
    rw [prepare_size] at range
    omega
  | succ k ih =>
    have prior := lt _ hk hi
    by_cases le : t < callClock xs s n k
    · exact ih (by omega) le
    by_cases eq : t = callClock xs s n k
    · exact ⟨k, hk, eq⟩
    obtain ⟨y, call⟩ := call_at (tight ..) hn sep hx hs src live code (k := k) hk
    exact (no_second_entry e tr code call sep hx hs hk (by omega) prior site).elim

/-- An exact characterization on the run support, independent of the
choice of price trace. There are no unaccounted calls between the visits. -/
def AllCalls (P : Program) (entry : State) (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) : Prop :=
  ∀ t < fuel xs s n, ∀ x ∈ (run P t entry).support,
    x.pc = entry.pc+31 ↔ ∃! k, k < Pick.count n ∧ t = callClock xs s n k

theorem all_calls (e : Execution W text writes P entry z (fuel xs s n) T L)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (hn : 0 < n) (sep : Apart d m writes)
    (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n entry.mem) (live : entry.halted = false) :
    AllCalls P entry xs s n := by
  obtain ⟨states, ops, tr, _⟩ := e.cost
  intro j hj x here
  constructor
  · intro pc
    rw [tr.path j hj.le] at here
    obtain rfl : x = states j := (PMF.mem_support_pure_iff _ _).mp here
    have top : j < guardClock xs s n (Pick.count n) + 4 := by
      rw [guard_final] at hj
      omega
    obtain ⟨i, hi, eq⟩ := before_guard e tr code hn sep hx hs src live hj pc le_rfl top
    exact ⟨i, ⟨hi, eq⟩, fun r hr => (call_strict xs s n).injective (hr.2.symm.trans eq)⟩
  · rintro ⟨i, ⟨hi, eq⟩, _⟩
    obtain ⟨y, call⟩ := call_at (tight ..) hn sep hx hs src live code hi
    rw [eq, call.reached] at here
    obtain rfl : x = y := (PMF.mem_support_pure_iff _ _).mp here
    exact call.site

#print axioms all_calls

end CVPRelease.PickLoop
