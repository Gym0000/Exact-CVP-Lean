import ExactCVP.ReleaseBatchChargeHistory

/-!
# Outcome-dependent charges inside the batch

The tail length j is the branch operand. The writer enters with j+1
remaining shots. A rejected observation pays the entire zero-row loop.
-/

namespace CVPRelease.BatchCharge

open SVPBoost (Reply Tape)
open ShortBits (width cap)
open Spec (Basis svpBits)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost)
open InputBounds (History requestLength requestLength_eq)

variable {r j k : ℕ}

/-- The program counter here is the decoder site, two instructions past
the batch entry. The last conditional jump tests the value zero. -/
def turnPrice (f p site size l b j : ℕ) (o : Reply r) : ℕ :=
  SVPBoost.callPrice f p site size l b +
    ShotStore.tailPrice f (site + (115 + 16*size)) (j+1) (ShotStore.replyWidth (cap l) o) r +
    (8 + width site + width j)

theorem turnPrice_eq (f p site size l b j : ℕ) (o : Reply r) :
    let store := site + (115 + 16*size) + 1
    turnPrice f p site size l b j o =
      Decode.price f p site size l b +
        (SVPBoost.blockPrice f store +
          ShotStore.price f store (j+1) (ShotStore.replyWidth (cap l) o) r) +
        Dyn.jumpPrice site j := by
  simp only [turnPrice, SVPBoost.callPrice_eq, ShotStore.tailPrice, ShortBits.width_eq]
  rfl

theorem turn_le (f p site size l b : ℕ) (o : Reply r) (h : j+1 ≤ k) :
    turnPrice f p site size l b j o ≤ (Dyn.cap f p site size k r l b).time := by
  have shot : SVPBoost.callPrice f p site size l b +
      ShotStore.tailPrice f (site + (115 + 16*size)) (j+1) (ShotStore.replyWidth (cap l) o) r ≤
      ShotStore.shotPrice f p site size k r l b :=
    (Nat.add_le_add_left (ShotStore.tail_bound f _ _ (cap l) o) _).trans
      (Dyn.enlarge f p site size r l b h)
  simp only [turnPrice, ShortBits.width_eq]
  exact Nat.add_le_add shot (jump_mono (le_refl site) (Nat.le_of_succ_le h))

/-- This recursion prices an observed list. It constructs no instructions. -/
def loopPrice (f p site size l b : ℕ) : Tape r → ℕ
  | [] => 0
  | o :: os => turnPrice f p site size l b os.length o + loopPrice f p site size l b os

theorem loop_le (f p site size l b : ℕ) (os : Tape r) (h : os.length ≤ k) :
    loopPrice f p site size l b os ≤ os.length * (Dyn.cap f p site size k r l b).time := by
  induction os with
  | nil => simp [loopPrice]
  | cons o os ih =>
    rw [loopPrice, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le h)) (turn_le f p site size l b o h)

/-- Charge the prologue once, followed by exactly the observed iterations. -/
def pathPrice (f p pc size l b : ℕ) (os : Tape r) : ℕ :=
  SVPBoost.blockPrice f (pc+2) * 2 + loopPrice f p (pc+2) size l b os

theorem path_le (f p pc size l b : ℕ) (os : Tape r) (h : os.length = k) :
    pathPrice f p pc size l b os ≤ Dyn.price f p pc size k r l b := by
  subst k
  exact Nat.add_le_add_left (loop_le f p (pc+2) size l b os le_rfl) _

/-- The fuel fits even if every reply is rejected and every store uses
the smaller zero-payload price. -/
theorem ticks_le_path (f p pc size l b : ℕ) (os : Tape r) (h : os.length = k) :
    Dyn.ticks r l b k ≤ pathPrice f p pc size l b os := by
  subst k
  have block (a : ℕ) : 1 ≤ SVPBoost.blockPrice f a := by
    simp only [SVPBoost.blockPrice]
    omega
  refine Nat.add_le_add (Nat.le_mul_of_pos_left _ (block _)) ?_
  induction os with
  | nil => simp [loopPrice]
  | cons o os ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, loopPrice, turnPrice_eq]
    refine Nat.add_le_add ?_ ih
    refine Nat.add_le_add (Nat.add_le_add (SvcRate.ticks_le_price ..)
      (Nat.add_le_add (block _) ?_)) ?_
    · unfold ShotStore.price
      exact Nat.le_mul_of_pos_left _ (by omega)
    · unfold Dyn.jumpPrice
      omega

variable {m n L : ℕ} {B : Basis m n} {x : Greedy.Tapes n} {S : Program} {U : Cost}

/-- Charge the rows in their recorded order, with the actual rejection
pattern and countdown at each cut. -/
def pathTotal (B : Basis m n) (x : Greedy.Tapes n) (S : Program) (U : Cost)
    (f p pc : Fin n → ℕ) : ℕ :=
  ShortBits.sumNat fun i : Fin n =>
    let l := requestLength (Greedy.query B x i)
    pathPrice (f i) (p i) (pc i) S.length l (U (n-i.val) l) (x i)

theorem pathTotal_eq (B : Basis m n) (x : Greedy.Tapes n) (S : Program) (U : Cost)
    (f p pc : Fin n → ℕ) :
    pathTotal B x S U f p pc = ∑ i : Fin n,
      let l := (svpBits (Greedy.query B x i)).length
      pathPrice (f i) (p i) (pc i) S.length l (U (n-i.val) l) (x i) := by
  simp only [pathTotal, ShortBits.sumNat_eq, requestLength_eq]

theorem pathTotal_le (h : History B S U x L) (f p pc : Fin n → ℕ) :
    pathTotal B x S U f p pc ≤ totalPrice B x S U f p pc := by
  rw [pathTotal_eq, totalPrice_eq]
  exact Finset.sum_le_sum fun i _ => path_le _ _ _ _ _ _ _ (h.realized i).1

theorem ticks_le_pathTotal (h : History B S U x L) (f p pc : Fin n → ℕ) :
    totalTicks B x U ≤ pathTotal B x S U f p pc := by
  rw [totalTicks_eq, pathTotal_eq]
  exact Finset.sum_le_sum fun i _ => ticks_le_path _ _ _ _ _ _ _ (h.realized i).1

#print axioms turnPrice
#print axioms turnPrice_eq
#print axioms turn_le
#print axioms loopPrice
#print axioms loop_le
#print axioms pathPrice
#print axioms path_le
#print axioms ticks_le_path
#print axioms pathTotal
#print axioms pathTotal_eq
#print axioms pathTotal_le
#print axioms ticks_le_pathTotal

end CVPRelease.BatchCharge
