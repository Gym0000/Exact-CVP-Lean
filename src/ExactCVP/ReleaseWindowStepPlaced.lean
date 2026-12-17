import ExactCVP.ReleaseWindowStepPrices

/-! # Arbitrary placement, return, and charges for the entire step -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm (space)
variable {entry z : State} {P : Program} {L : ℕ} {xs : Fin (n-h) → ℚ}

/-- One trajectory gives the real time sum, the frame, prefix bounds,
the execution of the embedded PickLoop and the two wrapper access logs. -/
structure Placed (a h : ℕ) (C : Cache n) (p : Fraction) (xs : Fin (n-h) → ℚ) (s : ℚ)
    (P : Program) (entry z : State) (L : ℕ) : Prop where
  output : Output a h C p xs s entry.mem z.mem
  execution : PickScan.Execution (window a h C p) text writes P entry z
    (fuel xs s n) (ticks n h) L
  actual : ∃ start last, Trace a h C p xs s P entry start last L
  prices : Metered P entry z (fuel xs s n) (addrBudget a n L)
    (wordBudget a n L (inputBits C p))
  count : fuel xs s n ≤ stepBudget n h
  cost : z.time ≤ entry.time + fee a n h L (inputBits C p)
  operands : PrefixBounds P entry (fuel xs s n) (ceiling a n h)
    (operandBudget a n L (inputBits C p))
  preserved : ∀ j ≤ fuel xs s n, ∀ r ∈ (run P j entry).support,
    Input a h C p r.mem ∧ SameOutside writes entry.mem r.mem ∧
    r.peak ≤ max entry.peak (space entry.mem + writes.card*(wordBudget a n L (inputBits C p)+10))

theorem placed (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p entry.mem)
    (live : entry.halted = false) :
    let xs := Pick.suffixData (gsLengthSq A) h
    ∃ z, Output a h (cache D X y) p xs s entry.mem z.mem ∧
      ∀ P, At P entry.pc (program entry.pc) → ∀ L, entry.pc+154 ≤ L →
      Placed a h (cache D X y) p xs s P entry z L := by
  intro xs
  have top := (tight a h (cache D X y) p).layout.room
  obtain ⟨z, k, out, go⟩ := PickScan.placed text_checked
    (by rw [text_size]; exact le_trans (by decide : 154 ≤ 256) top.le)
    registers (runs rep full hn high hh hs val x) live
  obtain ⟨_, path, _⟩ := exact_run (tight ..) rep full hn high hh hs val x
  refine ⟨z, out, fun P code L lim => ?_⟩
  have e := go P code L lim
  rw [Attempt.steps_unique e.path path] at e
  have wd := operand_bound (L := L) hh (cache D X y) p a
  refine ⟨out, e, trace rep full hn high hh hs val x live code lim,
    metered hh e code lim, e.count.trans (steps_bound n h),
    e.time.trans (Nat.add_le_add_left (charge_bound hh _ _ _) _),
    e.data.bounds.mono le_rfl wd, fun j hj r hr => ?_⟩
  have f := e.preserved hj hr
  refine ⟨x.frame high f, f, (e.resources j hj r hr).2.2.trans ?_⟩
  apply max_le_max_left
  apply Nat.add_le_add_left
  unfold PickScan.extra wordBudget
  exact Nat.mul_le_mul_left _ (by omega)

theorem Placed.continue_run (e : Placed a h C p xs s P entry z L) (j : ℕ) :
    run P (fuel xs s n + j) entry = run P j z :=
  e.execution.continue_run j

theorem Placed.returned (e : Placed a h C p xs s P entry z L) :
    Runs (window a h C p) text entry.mem (ticks n h) writes (Output a h C p xs s entry.mem) ∧
    PrefixIn text entry.mem (fuel xs s n) writes ∧ SameOutside writes entry.mem z.mem ∧
    run P (fuel xs s n) entry = PMF.pure z ∧ z.pc = entry.pc + 154 ∧ z.halted = false := by
  have x := e.execution
  exact ⟨⟨z.mem, _, x.path, x.count, e.output, x.frame, x.pre⟩, x.pre, x.frame, x.span.run,
    x.pc, x.live⟩

/-- A placement for any prefix and any continuation. -/
def host (before after : Program) := before ++ (program before.length ++ after)

theorem host_at (before after : Program) :
    At (host before after) before.length (program before.length) := by
  have h := (At.self (before ++ (program before.length ++ after))).right.left
  rw [Nat.zero_add] at h
  exact h

#print axioms host
#print axioms placed
#print axioms Placed.returned
#print axioms Placed.continue_run

end CVPRelease.WindowStep
