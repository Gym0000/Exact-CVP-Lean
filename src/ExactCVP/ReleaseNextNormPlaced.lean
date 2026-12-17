import ExactCVP.ReleaseNextNormMetered

/-! # Placement and a uniform charge independent of the winning candidate -/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open WindowStep (inputBits wordBudget addrBudget dataBudget operandBudget Metered ceiling)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {F k : ℕ}

/-- One bound valid at all offsets of a rank-n problem. F bounds the
two supplied words, D, and the diagonal and predecessor fields. -/
def workingBits (n F : ℕ) :=
  7*F + (ScalarBounds.bits n + 2) + 24*Nat.pow (ScalarBounds.bits n + 2) 4 + 1

def stepBudget (n F : ℕ) :=
  WindowStep.stepBudget n 0 + (20 + 12*(7*workingBits n F + 5))

def fee (a n L F : ℕ) :=
  ReverseRAM.charge (addrBudget a n L) (dataBudget F (ScalarBounds.bits n)) (stepBudget n F)

def extraSpace (a n L F : ℕ) := 57 * (wordBudget a n L F + 10)

theorem allowance_le (fit : inputBits C p ≤ F) (h : ℕ) :
    allowance C h p ≤ workingBits n F := by
  have size := WindowStep.width_bound 0 h C p
  change 36*allowance C h p+16 ≤ 36*workingBits n (inputBits C p)+16 at size
  unfold workingBits at *
  omega

theorem steps_bound (fit : inputBits C p ≤ F) (h : ℕ) :
    ticks C h p ≤ stepBudget n F := by
  apply Nat.add_le_add
  · refine (WindowStep.steps_bound n h).trans ?_
    unfold WindowStep.stepBudget PickLoop.stepBound
    apply Nat.add_le_add_left
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le n h)) _
  · have := allowance_le fit h
    omega

theorem operand_mono {d : ℕ} (le : d ≤ F) (a n L : ℕ) :
    operandBudget a n L d ≤ operandBudget a n L F := by
  unfold operandBudget dataBudget WindowStep.width
  omega

theorem charge_bound (hh : h ≤ n) (fit : inputBits C p ≤ F) (a L : ℕ) :
    let W := window a h C p
    ReverseRAM.charge (addressBits (max W.hi L)) W.width (ticks C h p) ≤ fee a n L F := by
  intro W
  have addr := WindowStep.addr_bound a n h L hh
  have wd : W.width ≤ dataBudget F (ScalarBounds.bits n) := by
    change 36*allowance C h p + 16 ≤ 36*workingBits n F+16
    have := allowance_le fit h
    omega
  apply Nat.mul_le_mul _ (steps_bound fit h)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add wd addr) 3) 2)

/-- Real clock sum and uniform resources on every prefix, including the
endpoints. Only changed words are charged as extra space on dirty RAM. -/
structure Budget (a h : ℕ) (C : Cache n) (p : Fraction) (P : Program) (entry z : State)
    (k L F : ℕ) : Prop where
  size : allowance C h p ≤ workingBits n F
  steps : k ≤ stepBudget n F
  prices : Metered P entry z k (addrBudget a n L) (wordBudget a n L F)
  cost : z.time ≤ entry.time + fee a n L F
  operands : PrefixBounds P entry k (ceiling a n h) (operandBudget a n L F)
  preserved : ∀ j ≤ k, ∀ w ∈ (run P j entry).support,
    Input a h C p w.mem ∧ SameOutside writes entry.mem w.mem ∧
    (∀ r, w.mem r = entry.mem r ∨ bits (w.mem r) ≤ wordBudget a n L F) ∧
    space w.mem ≤ space entry.mem + extraSpace a n L F ∧
    w.peak ≤ max entry.peak (space entry.mem + extraSpace a n L F)

/-- Physical execution of the whole text, with a distinguished intermediate
state which is the original WindowStep return on this very host. -/
structure Placed (a h : ℕ) (C : Cache n) (p : Fraction) (xs : Fin (n-h) → ℚ) (s : ℚ)
    (P : Program) (entry z : State) (L : ℕ) : Prop where
  output : Output a h C p xs s entry.mem z.mem
  execution : PickScan.Execution (window a h C p) text writes P entry z
    (fuel C h p xs s) (ticks C h p) L
  actual : ∃ mid, Branch a h C p xs s P entry mid z L
  budget : ∀ F, inputBits C p ≤ F → Budget a h C p P entry z (fuel C h p xs s) L F

theorem placed (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n) (hs : 0 < s)
    (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p entry.mem)
    (live : entry.halted = false) :
    let C := cache D X y
    let xs := Pick.suffixData (gsLengthSq A) h
    ∃ z, Output a h C p xs s entry.mem z.mem ∧
      ∀ P, At P entry.pc (program entry.pc) → ∀ L, entry.pc+191 ≤ L →
        Placed a h C p xs s P entry z L := by
  intro C xs
  have top := (WindowStep.tight a h C p).layout.room
  have size : (lowered text).size ≤ (window a h C p).hi := by rw [text_size]; omega
  obtain ⟨z, _, out, go⟩ := PickScan.placed text_checked size WindowStep.registers
    (runs rep full hn high hh hs val x) live
  obtain ⟨_, path, _⟩ := exact_run (WindowStep.tight ..) rep full hn high hh hs val x
  refine ⟨z, out, fun P code L lim => ?_⟩
  have e := go P code L lim
  rw [Attempt.steps_unique e.path path] at e
  obtain ⟨mid, br⟩ := branch rep full hn high hh hs val x live code lim e.span.run
  have prices := metered hh lim br e
  refine ⟨out, e, ⟨mid, br⟩, fun F fit => ?_⟩
  have wd := operand_mono fit a n L
  have op := (WindowStep.operand_bound (L := L) hh C p a).trans wd
  have wide : 2*((window a h C p).env 0).width + 1 ≤ wordBudget a n L F :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 op) 1
  have grow : PickScan.extra writes.card ((window a h C p).env 0).width ≤ extraSpace a n L F := by
    rw [writes_card]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right wide 10)
  refine ⟨allowance_le fit h, e.count.trans (steps_bound fit h),
    metered_mono prices (Nat.add_le_add_right (Nat.mul_le_mul_left 2 wd) 1),
    e.time.trans (Nat.add_le_add_left (charge_bound hh fit a L) _),
    e.data.bounds.mono le_rfl op, fun j hj w hw => ?_⟩
  have fr := e.preserved hj hw
  obtain ⟨words, sp, peak⟩ := e.resources j hj w hw
  exact ⟨x.frame high fr, fr, fun r => (words r).imp_right (fun b => b.trans wide),
    sp.trans (Nat.add_le_add_left grow _), peak.trans (max_le_max_left _ (Nat.add_le_add_left grow _))⟩

theorem Placed.returned (e : Placed a h C p xs s P entry z L) :
    Runs (window a h C p) text entry.mem (ticks C h p) writes (Output a h C p xs s entry.mem) ∧
    PrefixIn text entry.mem (fuel C h p xs s) writes ∧ SameOutside writes entry.mem z.mem ∧
    run P (fuel C h p xs s) entry = PMF.pure z ∧ z.pc = entry.pc+191 ∧ z.halted = false := by
  have go := e.execution
  exact ⟨⟨z.mem, _, go.path, go.count, e.output, go.frame, go.pre⟩, go.pre, go.frame,
    go.span.run, go.pc, go.live⟩

theorem Placed.continue_run (e : Placed a h C p xs s P entry z L) (j : ℕ) :
    run P (fuel C h p xs s + j) entry = run P j z := e.execution.continue_run j

/-- The original caller words and the complete high memory survive every
prefix. The explicit exclusions above 100 are exactly the old scratch bank. -/
theorem Placed.caller (e : Placed a h C p xs s P entry z L)
    (hk : k ≤ fuel C h p xs s) {w : State} (hw : w ∈ (run P k entry).support) :
    Input a h C p w.mem ∧
    (∀ r, 100 ≤ r → (r < 200 ∨ r = 205 ∨ (210 ≤ r ∧ r ≤ 213) ∨
      (216 < r ∧ r < 256) ∨ 256 < r) → w.mem r = entry.mem r) ∧
    (∀ r, 257 ≤ r → w.mem r = entry.mem r) := by
  obtain ⟨x, fr, _⟩ := (e.budget _ le_rfl).preserved k hk w hw
  refine ⟨x, fun r lo hr => fr r ?_, fun r hi => fr r ?_⟩
  all_goals rw [mem_writes]; omega

theorem Placed.stopped (e : Placed a h C p xs s P entry z L) (hc : cut xs s n = n-h) :
    fuel C h p xs s = WindowStep.fuel xs s n + 1 ∧ z.mem 55 = 1 ∧
    z.mem 56 = entry.mem 56 ∧ z.mem 57 = entry.mem 57 ∧
    Untouched P entry (fuel C h p xs s) 56 ∧ Untouched P entry (fuel C h p xs s) 57 := by
  obtain ⟨mid, br⟩ := e.actual
  obtain ⟨_, one, _, untouched⟩ := br.stopped hc
  exact ⟨by rw [fuel, one], e.output.words.2.1.mpr hc, (e.output.skipped hc).1,
    (e.output.skipped hc).2, untouched⟩

#print axioms workingBits
#print axioms fee
#print axioms stepBudget
#print axioms extraSpace
#print axioms allowance_le
#print axioms charge_bound
#print axioms placed
#print axioms Placed.returned
#print axioms Placed.caller
#print axioms Placed.stopped

end CVPRelease.NextNorm
