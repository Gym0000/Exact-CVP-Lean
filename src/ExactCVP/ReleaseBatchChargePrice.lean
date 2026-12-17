import ExactCVP.ReleaseDynRate
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseInputBoundsService

/-!
# Cost of a runtime-counted SVP batch

The inequalities here apply to the numerical arguments of the placed code.
The guest time is one of those arguments, independent of rank and length.
-/

namespace CVPRelease.BatchCharge

open CVP.Parameters (Cost HasRate)
open LinftySVP.Algorithm (Program addressBits)
open InputBounds (W W_rate clock clock_rate clock_le)
open SvcRate (SmallBits)

variable {f f' p p' pc pc' size size' k k' r r' l l' b b' w w' : ℕ}

theorem block_mono (hf : f ≤ f') (hi : pc ≤ pc') :
    SVPBoost.blockPrice f pc ≤ SVPBoost.blockPrice f' pc' := by
  have h := Nat.size_le_size (max_le_max hf hi)
  simp only [SVPBoost.blockPrice, ShortBits.width_eq]
  gcongr

/-- Widths of both the counter and the relocated store endpoint matter.
The row length is charged even when the reply is absent. -/
theorem store_mono (hf : f ≤ f') (hi : pc ≤ pc') (hk : k ≤ k')
    (hw : w ≤ w') (hr : r ≤ r') :
    ShotStore.price f pc k w r ≤ ShotStore.price f' pc' k' w' r' := by
  have h := Nat.size_le_size (max_le_max hf (Nat.add_le_add_right hi 18))
  have count := Nat.size_le_size hk
  simp only [ShotStore.price, ShotStore.wordBound, ShortBits.width_eq, ShotStore.ticks_eq]
  gcongr

theorem jump_mono (hi : pc ≤ pc') (hk : k ≤ k') :
    Dyn.jumpPrice pc k ≤ Dyn.jumpPrice pc' k' :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.size_le_size hi) _) (Nat.size_le_size hk)

theorem shot_mono (hf : f ≤ f') (hp : p ≤ p') (hi : pc ≤ pc') (hs : size ≤ size')
    (hk : k ≤ k') (hr : r ≤ r') (hl : l ≤ l') (hb : b ≤ b') :
    ShotStore.shotPrice f p pc size k r l b ≤
      ShotStore.shotPrice f' p' pc' size' k' r' l' b' := by
  have next : pc + (115 + 16*size) + 1 ≤ pc' + (115 + 16*size') + 1 := by omega
  simp only [ShotStore.shotPrice, SVPBoost.callPrice_eq, ShotStore.tailPrice]
  exact Nat.add_le_add (SvcRate.price_mono hf hp hi hs hl hb)
    (Nat.add_le_add (block_mono hf next)
      (store_mono hf next hk (Nat.div_le_div_right (ShortBits.cap_mono hl)) hr))

/-- The save, the relocated decoder, the pointer reload, the returning row
writer and the conditional transfer, including the last fall-through. -/
theorem price_eq (f p pc size k r l b : ℕ) :
    let site := pc + 2
    let store := site + (115 + 16*size) + 1
    Dyn.price f p pc size k r l b =
      SVPBoost.blockPrice f site * 2 +
      k * (Decode.price f p site size l b +
        (SVPBoost.blockPrice f store + ShotStore.price f store k (ShortBits.cap l / 2) r) +
        (8 + addressBits site + addressBits k)) := by
  simp only [Dyn.price, Dyn.cap, ShotStore.shotPrice, SVPBoost.callPrice_eq,
    ShotStore.tailPrice, Dyn.jumpPrice]

theorem ticks_eq (k r l b : ℕ) :
    Dyn.ticks r l b k = 2 + k * (Decode.ticks l b + (1 + (9*r + 8)) + 1) := by
  rw [Dyn.ticks, ShotStore.shotTicks, ShotStore.ticks_eq]

/-- All arguments may be increased independently, including the repetition
count used both as a multiplier and as an operand of the loop. -/
theorem price_mono (hf : f ≤ f') (hp : p ≤ p') (hi : pc ≤ pc') (hs : size ≤ size')
    (hk : k ≤ k') (hr : r ≤ r') (hl : l ≤ l') (hb : b ≤ b') :
    Dyn.price f p pc size k r l b ≤ Dyn.price f' p' pc' size' k' r' l' b' := by
  have site := Nat.add_le_add_right hi 2
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (block_mono hf site))
    (Nat.mul_le_mul hk (Nat.add_le_add (shot_mono hf hp site hs hk hr hl hb)
      (jump_mono site hk)))

variable {n L : ℕ} {U F P I : Cost} {ρ : ℝ}

/-- Executable form of the loop charge. Use logarithms for the two branch
operands, as in the other components of the physical price. -/
def batchPrice (f p pc size k r l b : ℕ) : ℕ :=
  let site := pc + 2
  SVPBoost.blockPrice f site * 2 +
    k * (ShotStore.shotPrice f p site size k r l b +
      (8 + ShortBits.width site + ShortBits.width k))

theorem batchPrice_eq (f p pc size k r l b : ℕ) :
    batchPrice f p pc size k r l b = Dyn.price f p pc size k r l b := by
  simp only [batchPrice, ShortBits.width_eq]
  rfl

/-- One projected batch, bounded solely in the original CVP parameters.
Only the external address bounds enter the three placement arguments. -/
def batchBudget (S : Program) (U F P I : Cost) : Cost := fun n L =>
  batchPrice (F n L) (P n L) (I n L) S.length (Driver.rounds n) n (W L) (clock U n L)

theorem batchBudget_eq (S : Program) (U F P I : Cost) (n L : ℕ) :
    batchBudget S U F P I n L =
      Dyn.price (F n L) (P n L) (I n L) S.length (Driver.rounds n) n (W L) (clock U n L) :=
  batchPrice_eq ..

/-- Exactly one batch per proper cut. The inner multiplier is in Dyn.price. -/
def budget (S : Program) (U F P I : Cost) : Cost := fun n L =>
  n * batchBudget S U F P I n L

theorem batch_le (S : Program) (U : Cost) (hf : f ≤ F n L) (hp : p ≤ P n L)
    (hi : pc ≤ I n L) (hr : r ≤ n) (hl : l ≤ W L) :
    Dyn.price f p pc S.length (Driver.rounds n) r l (U r l) ≤ batchBudget S U F P I n L := by
  rw [batchBudget_eq]
  exact price_mono hf hp hi le_rfl le_rfl hr hl (clock_le U hr hl)

theorem batchBudget_rate (hr : 0 ≤ ρ) (hu : HasRate U ρ) (hf : SmallBits F)
    (hp : SmallBits P) (hi : SmallBits I) (S : Program) :
    HasRate (batchBudget S U F P I) ρ := by
  unfold batchBudget
  simp only [batchPrice_eq]
  exact Dyn.rate hr hf hp hi (LinkRate.rank_rate.add (LinkRate.const_rate 3))
    LinkRate.rank_rate W_rate (clock_rate hr hu) S.length

theorem budget_rate (hr : 0 ≤ ρ) (hu : HasRate U ρ) (hf : SmallBits F)
    (hp : SmallBits P) (hi : SmallBits I) (S : Program) :
    HasRate (budget S U F P I) ρ := by
  have h := LinkRate.rank_rate.mul (batchBudget_rate hr hu hf hp hi S)
  rw [zero_add] at h
  exact h

#print axioms Dyn.program
#print axioms Dyn.ticks
#print axioms batchPrice
#print axioms batchPrice_eq
#print axioms batchBudget
#print axioms batchBudget_eq
#print axioms budget
#print axioms block_mono
#print axioms store_mono
#print axioms jump_mono
#print axioms shot_mono
#print axioms price_eq
#print axioms ticks_eq
#print axioms price_mono
#print axioms batch_le
#print axioms batchBudget_rate
#print axioms budget_rate

end CVPRelease.BatchCharge
