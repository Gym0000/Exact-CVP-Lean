import ExactCVP.ReleaseRoundRun
import ExactCVP.ReleaseTrialTable
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseFinishRate
import ExactCVP.ReleaseLinkRate

/-!
# Exact per-visit prices in binary endpoint coordinates

The parameter `a` is a bit length, including at zero. No address is
reconstructed by exponentiating it. The header, both jump targets and
the end of the placed image stay fixed while the arena grows.
-/
namespace CVPRelease.RoundRate

open RoundImage (Core Branches)
open TrialFold (Fees)
open ShortBits (width width_eq)

variable {m n : ℕ}

/-- The five PC contributions to the physical dispatch bound. -/
def pcBits (b : Branches) (pc : ℕ) :=
  width (RoundImage.head pc) + width (RoundImage.send b pc) + width (RoundImage.cold pc) +
    width (RoundImage.hot b pc) + width (RoundImage.score b pc)

def operandAt (b : Branches) (pc a w n : ℕ) :=
  pcBits b pc + 4*a + 5*w + width n

def inspectAt (b : Branches) (pc a w n : ℕ) :=
  NextTurn.budget (operandAt b pc a w n) 21

def branchAt (target a : ℕ) := 9 + width target + a

theorem branch_eq (target a : ℕ) : branchAt target a = SmallDispatch.branchFee target a := by
  rw [branchAt, width_eq]
  rfl

/-- The direct body jumps over the paired image. -/
def jumpAt (b : Branches) (pc a : ℕ) :=
  branchAt (RoundImage.score b pc) a

/-- The score update includes the taken back edge on register 212. -/
def scoreAt (b : Branches) (pc a w m n : ℕ) :=
  let addr := max a (width (RoundImage.donePC b pc))
  let words := 4*w + 2*width n + width m + addr + 5
  (1 + 3*addr + Nat.pow (words+1) 2) * (m*(10*n+17)+30) +
    branchAt (RoundImage.head pc) a

def finishAt (b : Branches) (pc a w n : ℕ) :=
  inspectAt b pc a w n + TurnWinner.finishFee a

def feesAt (b : Branches) (pc a w m n D H : ℕ) : Fees :=
  let i := inspectAt b pc a w n
  let s := scoreAt b pc a w m n
  ⟨i + (D + jumpAt b pc a + s), i + (H + s), i + s, finishAt b pc a w n⟩

/-- `k` already includes the copy factor. -/
def total (f : Fees) (x k : ℕ) :=
  27 + (x*f.direct + (f.fallback + k*f.trial) + f.done)

def paired (r : Core m n) := r.refs.xs.length * r.refs.ys.length * r.refs.N

theorem size_max (x y : ℕ) : (max x y).size = max x.size y.size := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Nat.size_le_size h)]
  · rw [max_eq_left h, max_eq_left (Nat.size_le_size h)]

section Exact
variable (r : Core m n) (b : Branches) (pc D H : ℕ)

theorem operand_eq :
    RoundImage.operand r b pc = operandAt b pc r.top.size r.width n := by
  simp only [RoundImage.operand, operandAt, pcBits, width_eq]

theorem inspect_eq :
    RoundImage.inspect r b pc = inspectAt b pc r.top.size r.width n := by
  rw [RoundImage.inspect, operand_eq, inspectAt]

theorem directJump_eq :
    RoundImage.directJump r b pc = jumpAt b pc r.top.size := (branch_eq ..).symm

theorem scoreFee_eq :
    RoundImage.scoreFee r b pc = scoreAt b pc r.top.size r.width m n := by
  simp only [RoundImage.scoreFee, TurnWinner.fee, ScoreRAM.tickPrice, ScoreRAM.wordBound,
    max_self, size_max, scoreAt, width_eq, branch_eq, Nat.pow_eq]

theorem finishFee_eq :
    RoundImage.finishFee r b pc = finishAt b pc r.top.size r.width n := by
  rw [RoundImage.finishFee, inspect_eq, finishAt]

theorem fees_eq :
    RoundImage.fees r b pc D H = feesAt b pc r.top.size r.width m n D H := by
  simp only [RoundImage.fees, feesAt, inspect_eq, scoreFee_eq, directJump_eq, finishFee_eq]

theorem costAll_eq :
    RoundImage.costAll r b pc D H =
      total (feesAt b pc r.top.size r.width m n D H) r.refs.xs.length (paired r) := by
  rw [RoundImage.costAll, fees_eq]
  simp only [TrialFold.bill, total, paired, Nat.mul_assoc]

/-- The exact chronological sum includes a final unsuccessful header test. -/
theorem costAll_script :
    RoundImage.costAll r b pc D H =
      27 + (((r.script.map (TrialFold.fee (RoundImage.fees r b pc D H))).sum) +
        RoundImage.finishFee r b pc) :=
  congrArg (27 + ·) (TrialFold.prices (RoundImage.fees r b pc D H)
    r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length r.refs.N).symm

/-- The overhead alone, charged once with no branch time. -/
theorem split_cost :
    RoundImage.costAll r b pc D H = RoundImage.costAll r b pc 0 0 +
      r.refs.xs.length * D + paired r * H := by
  rw [costAll_eq, costAll_eq]
  simp only [total, feesAt]
  ring

end Exact

/-- The component order keeps the two multiplicities independent. -/
structure Below (f g : Fees) : Prop where
  direct : f.direct ≤ g.direct
  trial : f.trial ≤ g.trial
  fallback : f.fallback ≤ g.fallback
  done : f.done ≤ g.done

section Mono
variable {b : Branches} {pc a a' w w' m' n' D D' H H' : ℕ}

theorem operand_mono (ha : a ≤ a') (hw : w ≤ w') (hn : n ≤ n') :
    operandAt b pc a w n ≤ operandAt b pc a' w' n' := by
  have h := Nat.size_le_size hn
  simp only [operandAt, width_eq]
  omega

theorem inspect_mono (ha : a ≤ a') (hw : w ≤ w') (hn : n ≤ n') :
    inspectAt b pc a w n ≤ inspectAt b pc a' w' n' :=
  RoundImage.charged (operand_mono ha hw hn) le_rfl

theorem branch_mono (target : ℕ) (ha : a ≤ a') :
    branchAt target a ≤ branchAt target a' :=
  Nat.add_le_add_left ha _

theorem directJump_mono (ha : a ≤ a') : jumpAt b pc a ≤ jumpAt b pc a' :=
  branch_mono _ ha

theorem scoreFee_mono (ha : a ≤ a') (hw : w ≤ w') (hm : m ≤ m') (hn : n ≤ n') :
    scoreAt b pc a w m n ≤ scoreAt b pc a' w' m' n' := by
  have x := Nat.size_le_size hm
  have y := Nat.size_le_size hn
  simp only [scoreAt, width_eq, Nat.pow_eq]
  apply Nat.add_le_add _ (branch_mono _ ha)
  gcongr

theorem finishFee_mono (ha : a ≤ a') (hw : w ≤ w') (hn : n ≤ n') :
    finishAt b pc a w n ≤ finishAt b pc a' w' n' :=
  Nat.add_le_add (inspect_mono ha hw hn) (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ha) _)

theorem fees_mono (ha : a ≤ a') (hw : w ≤ w') (hm : m ≤ m') (hn : n ≤ n')
    (hd : D ≤ D') (hh : H ≤ H') :
    Below (feesAt b pc a w m n D H) (feesAt b pc a' w' m' n' D' H') := by
  have i := inspect_mono (b := b) (pc := pc) ha hw hn
  have s := scoreFee_mono (b := b) (pc := pc) ha hw hm hn
  exact ⟨Nat.add_le_add i (Nat.add_le_add (Nat.add_le_add hd (directJump_mono ha)) s),
    Nat.add_le_add i (Nat.add_le_add hh s), Nat.add_le_add i s, finishFee_mono ha hw hn⟩

theorem total_mono {f g : Fees} {x y k l : ℕ} (h : Below f g) (hx : x ≤ y) (hk : k ≤ l) :
    total f x k ≤ total g y l :=
  Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hx h.direct)
    (Nat.add_le_add h.fallback (Nat.mul_le_mul hk h.trial))) h.done) _

theorem costAll_mono {r : Core m n} {q : Core m' n'}
    (ha : r.top.size ≤ q.top.size) (hw : r.width ≤ q.width) (hm : m ≤ m') (hn : n ≤ n')
    (hd : D ≤ D') (hh : H ≤ H') (hx : r.refs.xs.length ≤ q.refs.xs.length)
    (hk : paired r ≤ paired q) :
    RoundImage.costAll r b pc D H ≤ RoundImage.costAll q b pc D' H' := by
  rw [costAll_eq, costAll_eq]
  exact total_mono (fees_mono ha hw hm hn hd hh) hx hk

end Mono

end CVPRelease.RoundRate
