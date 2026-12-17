import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseRootReturn
import ExactCVP.ReleaseFuelRate
import ExactCVP.ReleaseRoundStack

/-!
# Allocation at the list spine

The descending program saves fourteen words, then six more for every
actual frame including the terminal one. The second summand in the
ceiling accounts for the per-call space allowance on the way back.
-/

namespace CVPRelease.ListMeter

open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate rank_rate scale_rate addressBits_rate)
open RootReturn (Data)
open ListSpine (desc ceiling)
open WalkFinish (sum_size product_size)

variable {m n H g a grow h r k : ℕ} {D : Data m n}

def descentSpace (n : ℕ) := 14 + 6*(n+1)

def excess (n grow : ℕ) := descentSpace n + n*grow

/-- Only the bit lengths of the cursor, rank and growth enter here. -/
def ceilingBits (h r k : ℕ) := h + r + k + 7

theorem firstFree_eq (D : Data m n) (H g a : ℕ) :
    (desc D H g a).firstFree = H + 14 + 6*(desc D H g a).frames.length := rfl

theorem ceiling_eq (D : Data m n) (H g a grow : ℕ) :
    ceiling D H g a grow = H + 14 + 6*(desc D H g a).frames.length + n*grow := rfl

theorem firstFree_excess (D : Data m n) (H g a : ℕ) :
    (desc D H g a).firstFree - H = 14 + 6*(desc D H g a).frames.length ∧
    (desc D H g a).firstFree - H ≤ descentSpace n := by
  have len := (desc D H g a).length
  rw [firstFree_eq]
  unfold descentSpace
  omega

theorem ceiling_excess (D : Data m n) (H g a grow : ℕ) :
    ceiling D H g a grow - H = 14 + 6*(desc D H g a).frames.length + n*grow ∧
    ceiling D H g a grow - H ≤ excess n grow ∧
    ceiling D H g a grow ≤ H + excess n grow := by
  have len := (desc D H g a).length
  rw [ceiling_eq]
  unfold excess descentSpace
  omega

theorem offset_size (u v : ℕ) : (u+v).size ≤ u.size + v.size + 1 :=
  (sum_size ..).trans (by omega)

theorem descriptor_size (H : ℕ) : (H+14).size ≤ H.size + 5 :=
  offset_size H 14

theorem firstFree_size (D : Data m n) (H g a : ℕ) :
    (desc D H g a).firstFree.size ≤ H.size + n.size + 6 := by
  have hd := descriptor_size H
  have hn : (n+1).size ≤ n.size + 2 := offset_size n 1
  have hs : (6*(n+1)).size ≤ 3 + (n+1).size := product_size 6 (n+1)
  have alloc := Nat.size_le_size (Nat.mul_le_mul_left 6 (desc D H g a).length.2)
  rw [firstFree_eq]
  apply (sum_size ..).trans
  omega

theorem ceiling_size (D : Data m n) (g a : ℕ) (cur : H.size ≤ h)
    (rank : n.size ≤ r) (growth : grow.size ≤ k) :
    (ceiling D H g a grow).size ≤ ceilingBits h r k := by
  have start := firstFree_size D H g a
  have prod := product_size n grow
  unfold ceiling ceilingBits
  apply (sum_size ..).trans
  omega

theorem ceiling_size_exact (D : Data m n) (H g a grow : ℕ) :
    (ceiling D H g a grow).size ≤ ceilingBits H.size n.size grow.size :=
  ceiling_size D g a le_rfl le_rfl le_rfl

variable {f u v : Cost} {ρ σ : ℝ}

theorem descentSpace_rate : HasRate (fun n _ => descentSpace n) 0 :=
  (const_rate 14).add (scale_rate 6 (rank_rate.add (const_rate 1)))

theorem excess_rate (hr : 0 ≤ ρ) (hu : HasRate u ρ) :
    HasRate (fun n L => excess n (u n L)) ρ := by
  have prod := rank_rate.mul hu
  rw [zero_add] at prod
  exact (descentSpace_rate.raise hr).add prod

theorem ceilingBits_rate (hf : HasRate f 0) (hu : HasRate u 0) (hv : HasRate v 0) :
    HasRate (fun n L => ceilingBits (f n L) (u n L) (v n L)) 0 :=
  ((hf.add hu).add hv).add (const_rate 7)

/-- Growth and the incoming cursor may both have nonzero rates. -/
theorem address_rate (hf : HasRate f ρ) (hu : HasRate u σ) :
    HasRate (fun n L => ceilingBits (f n L).size n.size (u n L).size) 0 :=
  ceilingBits_rate (addressBits_rate hf) (addressBits_rate rank_rate) (addressBits_rate hu)

/-- The family can choose unrelated dimensions, inputs and placements at
each pair of indices. Only bounds on binary sizes are required. -/
theorem ceiling_rate {M : ℕ → ℕ → ℕ} (data : ∀ n L, Data (M n L) n)
    (H g a grow : Cost) (hf : HasRate f 0) (hu : HasRate u 0)
    (cur : ∀ n L, (H n L).size ≤ f n L) (growth : ∀ n L, (grow n L).size ≤ u n L) :
    HasRate (fun n L => (ceiling (data n L) (H n L) (g n L) (a n L) (grow n L)).size) 0 :=
  (ceilingBits_rate hf (addressBits_rate rank_rate) hu).mono
    (fun n L => ceiling_size _ _ _ (cur n L) le_rfl (growth n L))

#print axioms ceilingBits
#print axioms firstFree_eq
#print axioms ceiling_eq
#print axioms firstFree_excess
#print axioms ceiling_excess
#print axioms offset_size
#print axioms descriptor_size
#print axioms firstFree_size
#print axioms ceiling_size
#print axioms ceiling_size_exact
#print axioms descentSpace_rate
#print axioms excess_rate
#print axioms ceilingBits_rate
#print axioms address_rate
#print axioms ceiling_rate

end CVPRelease.ListMeter
