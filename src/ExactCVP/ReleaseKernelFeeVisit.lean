import ExactCVP.ReleaseKernelFeeRectangle

/-! # Pricing entry, inspection, reversal on rejection, and a paid visit -/

namespace CVPRelease.KernelFee

open LinftySVP.Algorithm (Program)
open GroupGate (Data)
open GroupKernel (finish basics)
open ScheduleRAM (budget)
open SmallDispatch (branchFee)

variable {m n A w pc K : ℕ} {D : Data m n} {Z : Program}

/-- Both the destination and the tested word are charged. -/
def jump (A : ℕ) := 9 + A + A

def entry (A : ℕ) :=
  jump A + (Transfers.price GroupBoot.links A + ((budget 6 A).time + jump A))

def credit (A : ℕ) :=
  (49 + 3*A + Nat.pow (A + 4*A + A + 33) 2) * (2*A + 33) + jump A

def clear (A : ℕ) :=
  (1 + 3*A + Nat.pow (A+3) 2) * RectPorts.ticks + GroupClear.fee

/-- Includes the late abort transfers and the handoff to the rectangle. -/
def admission (A : ℕ) :=
  GroupLoad.polynomial A A A + credit A + (Transfers.price GroupAbort.kill A + jump A) + clear A

def score (A : ℕ) := (1 + 3*A + Nat.pow (A+1) 2) * (A * (10*A + 17) + 32)

def visit (Z : Program) (K n A : ℕ) :=
  admission A + (rectangle Z K n A + RectKeep.extra A A + score A)

/-- Price of the forward test, the body and the actual backward edge. -/
def cycle (Z : Program) (K n A : ℕ) := jump A + visit Z K n A + jump A

theorem jump_le {target v : ℕ} (dest : target.size ≤ A) (word : v ≤ A) :
    branchFee target v ≤ jump A :=
  Nat.add_le_add (Nat.add_le_add_left dest 9) word

theorem transfers_le (xs : List Transfers.Link) (le : w ≤ A) :
    Transfers.price xs w ≤ Transfers.price xs A := by
  simp only [Transfers.price, budget, Nat.pow_eq]
  gcongr

theorem Widths.one (h : Widths D Z w pc A) : 1 ≤ A :=
  h.label 1 (by unfold finish; omega)

theorem entry_le (h : Widths D Z w pc A) :
    GroupEntry.overhead D pc (finish pc Z) ≤ entry A := by
  refine Nat.add_le_add (jump_le (h.label _ (by unfold finish; omega)) h.one)
    (Nat.add_le_add (transfers_le _ h.boot)
      (Nat.add_le_add ?_ (jump_le (h.label _ le_rfl) h.early)))
  have := h.early
  simp only [budget, Nat.pow_eq]
  gcongr

theorem loader_le (h : Widths D Z w pc A) :
    GroupVisit.loader D (basics D w) (pc+806+2) w ≤ GroupLoad.polynomial A A A := by
  have hm := h.rows
  have hw := h.load
  have ha := h.loaderAddress
  simp only [GroupVisit.loader, basics, GroupLoad.polynomial, GroupLoad.rate,
    GroupLoad.price, Nat.pow_eq]
  gcongr

theorem credit_le (h : Widths D Z w pc A) :
    GroupCredit.charge D.c (pc+806+2+828) (pc+806+2+779) n ≤ credit A := by
  have loc := h.label (pc+806+2+779) (by unfold finish; omega)
  have hw := h.credit
  have hn := h.rank
  unfold GroupCredit.charge credit
  refine Nat.add_le_add ?_ (jump_le (h.label _ (by unfold finish; omega)) h.one)
  simp only [Nat.pow_eq]
  gcongr

theorem clear_le (h : Widths D Z w pc A) :
    GroupClear.limit D (basics D w) (pc+806+2+828) ≤ clear A := by
  have := h.clearAddress
  simp only [GroupClear.limit, basics, clear, Nat.pow_eq]
  gcongr

theorem allowance_le (h : Widths D Z w pc A) :
    GroupVisit.allowance D (basics D w) (pc+806+2) (finish pc Z) w ≤ admission A :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (loader_le h) (credit_le h))
    (Nat.add_le_add (transfers_le _ h.top) (jump_le (h.label _ le_rfl) h.top))) (clear_le h)

theorem save_le (h : Widths D Z w pc A) :
    GroupVisit.overhead D (basics D w) ≤ RectKeep.extra A A := by
  have hw := h.save
  have ha := h.top
  unfold GroupVisit.overhead RectKeep.extra
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _)
    (Nat.mul_le_mul_left _ hw)

theorem score_le (h : Widths D Z w pc A) :
    GroupVisit.scoreCost D (basics D w) (GroupVisit.donePC Z (pc+806+2)) ≤ score A := by
  have hm := h.rows
  have hn := h.rank
  have hw := h.winner
  have ha := h.scoreAddress
  simp only [GroupVisit.scoreCost, basics, GroupWinner.fee, GroupWinner.price, score, Nat.pow_eq]
  gcongr

theorem work_le (h : Widths D Z w pc A) (K : ℕ) :
    GroupVisit.work D Z K w (pc+806+2) (finish pc Z) (basics D w) ≤ visit Z K n A :=
  Nat.add_le_add (allowance_le h)
    (Nat.add_le_add (Nat.add_le_add (tile_le h K) (save_le h)) (score_le h))

theorem first_le (h : Widths D Z w pc A) :
    GroupCycle.first D (pc+806) ≤ jump A :=
  jump_le (h.label _ (by unfold finish; omega)) h.quota

theorem last_le (h : Widths D Z w pc A) {target : ℕ} (le : target ≤ finish pc Z) :
    GroupCycle.last D (basics D w) target ≤ jump A :=
  jump_le (h.label _ le) h.top

/-- All three prices in the original reserve. The terminal price also
applies when the list of chosen groups is empty. -/
theorem funds_le (h : Widths D Z w pc A) (K : ℕ) :
    let f := GroupKernel.funds D Z K w pc
    f.group ≤ cycle Z K n A ∧ f.tile ≤ rectangle Z K n A ∧ f.finish ≤ jump A + jump A :=
  ⟨Nat.add_le_add (Nat.add_le_add (first_le h) (work_le h K))
    (last_le h (by unfold finish; omega)), tile_le h K,
    Nat.add_le_add (first_le h) (last_le h le_rfl)⟩

#print axioms jump
#print axioms entry
#print axioms credit
#print axioms clear
#print axioms admission
#print axioms score
#print axioms visit
#print axioms cycle
#print axioms entry_le
#print axioms allowance_le
#print axioms work_le
#print axioms funds_le

end CVPRelease.KernelFee
