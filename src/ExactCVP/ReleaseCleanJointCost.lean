import ExactCVP.ReleaseCleanJointResult

/-! # Charged steps, address width and sparse footprint -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

variable {W : Window} {B : Bases} {c : Params} {m n u k w dst : ℕ}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {s y v z : Mem}

variable {L d : ℕ}

/-- Payload width and address width enter the actual machine price.
The latter includes the placement of the caller's code. -/
def timeBound (c : Params) (u m n w d : ℕ) :=
  (u+1)*(rate c m n * ParityKeys.priceFor w d)

theorem time_le (small : (max W.hi L).size ≤ d) :
    W.unit L * ticks c u m n ≤ timeBound c u m n W.width d := by
  rw [ParityKeys.price_eq, Nat.mul_comm, timeBound, ticks, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (ParityKeys.price_mono small)

theorem finish_card (c : Params) (dst : ℕ) (f : Fin k → ℤ) (n : ℕ) :
    (finishWrites c dst f n).card ≤ 10 + (29 + k + (6 + (TrimRAM.selected c f).length*n)) := by
  unfold finishWrites TrimRAM.footprint TrimRAM.writes TrimRAM.indexWrites TrimRAM.gatherWrites
  exact (Finset.card_union_le ..).trans (Nat.add_le_add (by decide)
    ((Finset.card_union_le ..).trans (Nat.add_le_add
      ((Finset.card_union_le ..).trans (Nat.add_le_add (by decide) (by simp [rg])))
      ((Finset.card_union_le ..).trans (Nat.add_le_add (by decide) (by simp [rg]))))))

theorem gather_card (c : Params) (k : ℕ) :
    (gatherWrites c k).card ≤ 6 + (8+k) :=
  (Finset.card_union_le ..).trans (Nat.add_le_add (by decide)
    ((Finset.card_union_le ..).trans (Nat.add_le_add (by decide) (by simp [rg]))))

/-- No term proportional to the size of the parity universe. -/
theorem writes_card (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (B : Bases) (dst : ℕ) (xs : List (Coeff n)) :
    let k := (representatives A t xs).length
    let j := (answer c A t xs).length
    (writes B c dst A t X V xs).card ≤ 121 + 6*xs.length + 2*k + k*n + j*n := by
  have first := (Finset.card_union_le ..).trans (Nat.add_le_add
    (Represent.writes_card B X V xs) (gather_card c (ids X V xs).length))
  have all := (Finset.card_union_le ..).trans (Nat.add_le_add first
    (finish_card c dst (values X V (representatives A t xs)) n))
  refine all.trans ?_
  rw [scale.count xs, selected_length scale qpos xs]
  omega

theorem space_bound (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (B : Bases) (dst : ℕ) (xs : List (Coeff n)) :
    (writes B c dst A t X V xs).card ≤ 121 + xs.length*(8+2*n) := by
  have k := winner_count scale xs
  have kn := Nat.mul_le_mul_right n k
  have j := (TrimRAM.selected_le c (values X V (representatives A t xs))).trans k
  rw [selected_length scale qpos xs] at j
  have jn := Nat.mul_le_mul_right n j
  rw [Nat.mul_add, Nat.mul_left_comm xs.length 2]
  exact (writes_card scale qpos B dst xs).trans (by omega)

/-- The exact cost of the last four fragments plus the representative cap. -/
noncomputable def budget (c : Params) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) :=
  scoredTicks xs.length m n (ids X V xs).length +
    finishTicks c (values X V (representatives A t xs)) n

theorem budget_le (scale : Scaled A t c.e X V) (xs : List (Coeff n)) :
    budget c A t X V xs ≤ ticks c xs.length m n :=
  tick_bound (ids_le xs) (winner_count scale xs) _

#print axioms timeBound
#print axioms time_le
#print axioms writes_card
#print axioms space_bound
#print axioms budget_le

end CVPRelease.CleanJoint
