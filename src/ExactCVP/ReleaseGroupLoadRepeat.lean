import ExactCVP.ReleaseGroupLoadInit

/-! # Two consecutive groups sharing all temporary storage -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

/-- Only the caller advances 172. A single visit always preserves it. -/
def stepOps : Ops := [.const r[23] 1, .add r[172] r[172] r[23]]

def stepRegs : Finset ℕ := {23,172}
def stepWindow (b : Bases) : Window := ⟨258, b.F, 0, by decide⟩
def twoVisits : Text := .seq groupLoad (.seq (block stepOps) groupLoad)
def twoProgram (pc : ℕ) : Program := fragment ctl (lowered twoVisits) pc

theorem two_clean : coinFree (lowered twoVisits) = true :=
  coinFree_seq clean (coinFree_seq rfl clean)

theorem two_size : (lowered twoVisits).size = 1560 := rfl

theorem step_exact (a : Entry b j raw C A h p s) (hj : j < (chosen raw).length)
    (hi : b.F ≤ W.hi) :
    ∃ v, ExactRun W (block stepOps) s v 2 stepRegs ∧ Entry b (j+1) raw C A h p v := by
  have safe : safeBlock W stepOps s := by
    have := a.high.space.high
    have := a.high.space.desc.bound
    have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    simp [stepOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, a.bank.index]
    repeat' apply And.intro
    all_goals first | exact one | apply address_word; omega | omega
  have wr : writesIn stepRegs stepOps s := by
    simp [stepOps, writesIn, Named.Op.lower, writeAddress, stepRegs]
  have path := ExactRun.ofBlock _ safe wr
  refine ⟨_, path, a.changeIndex ?_ ?_ ?_⟩
  · intro i lo _
    exact path.frame i (by simp only [stepRegs, Finset.mem_insert, Finset.mem_singleton]; omega)
  · intro i lo _ ne
    exact path.frame i (by simp only [stepRegs, Finset.mem_insert, Finset.mem_singleton]; omega)
  · simp [stepOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, a.bank.index]

/-- All three component paths are in the same host program. -/
structure Consecutive (b : Bases) (raw : List (Pair n)) (d e : Coeff n) (j : ℕ)
    (C : Cleared m n) (A : IntTable u n) (h : Coeff n) (p : Pairs raw.length u)
    (P : Program) (t x y q : State) (k l : ℕ) : Prop where
  first : Returned b j raw d C A h p P t x k
  step : DistinctRows.Placed (stepWindow b) (x.pc+2) (block stepOps) P x y 2 2 stepRegs
  second : Returned b (j+1) raw e C A h p P y q l
  path : run P (k+2+l) t = PMF.pure q
  pc : q.pc = t.pc+1560
  prior : ∀ i, 256 < i → i < b.F → q.mem i = t.mem i

theorem two_placed (a : Entry b j raw C A h p t.mem) (hj : j+1 < (chosen raw).length)
    (live : t.halted = false) (code : At P t.pc (twoProgram t.pc)) :
    let d := (chosen raw)[j]'(by omega)
    let e := (chosen raw)[j+1]
    ∃ x y q k l, Consecutive b raw d e j C A h p P t x y q k l := by
  have lt : j < (chosen raw).length := by omega
  change At P t.pc (fragment ctl (lowered (.seq groupLoad (.seq (block stepOps) groupLoad)))
    t.pc) at code
  obtain ⟨x, k, first⟩ := placed a lt live code.first
  have tail : At P x.pc (fragment ctl (lowered (.seq (block stepOps) groupLoad)) x.pc) := by
    rw [first.returnPC]
    exact code.second
  obtain ⟨s, step, entry⟩ := step_exact (W := stepWindow b) first.visit.entry lt le_rfl
  obtain ⟨y, pc, running, out, span, time, pre, fr⟩ :=
    step.placed (post := fun v => v = s) rfl P x rfl first.live tail.first (x.pc+2) le_rfl
  subst s
  have between : DistinctRows.Placed (stepWindow b) (x.pc+2) (block stepOps)
      P x y 2 2 stepRegs :=
    ⟨le_rfl, span.run, pc, running, span, time, time, step.frame, step.writes, pre, fr⟩
  have last : At P y.pc (program y.pc) := by rw [pc]; exact tail.second
  obtain ⟨q, l, second⟩ := placed entry hj running last
  refine ⟨x, y, q, k, l, first, between, second, ?_, ?_, ?_⟩
  · rw [LinftySVP.Algorithm.run_add, LinftySVP.Algorithm.run_add, first.path,
      PMF.pure_bind, between.path, PMF.pure_bind, second.path]
  · change y.pc = x.pc+2 at pc
    rw [second.returnPC, pc, first.returnPC]
  · intro i hi ltF
    have keep := step.frame i (by simp only [stepRegs, Finset.mem_insert, Finset.mem_singleton]; omega)
    exact (second.visit.saved.prior i hi ltF).trans (keep.trans (first.visit.saved.prior i hi ltF))

variable {x y : State} {e : Coeff n} {l : ℕ}

/-- Both visits use the same address and data widths in this upper bound. -/
theorem Consecutive.price (o : Consecutive b raw d e j C A h p P t x y q k l) :
    let unit := fee b C A h p (t.pc+1560)
    q.time ≤ t.time + OnlineLimit.preparation raw unit d +
      (stepWindow b).unit (x.pc+2)*2 + OnlineLimit.preparation raw unit e := by
  have hi : y.pc ≤ t.pc+1560 := by rw [← o.pc, o.second.returnPC]; omega
  exact (o.second.cost hi).trans (Nat.add_le_add_right
    (o.step.time.trans (Nat.add_le_add_right (o.first.cost (Nat.le_add_right t.pc 1560)) _)) _)

#print axioms stepOps
#print axioms stepWindow
#print axioms twoVisits
#print axioms twoProgram
#print axioms step_exact
#print axioms two_placed
#print axioms Consecutive.price

end CVPRelease.GroupLoad
