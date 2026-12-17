import ExactCVP.ReleaseBucketJointCode

/-! # Common bounds for the three machine spans -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot


variable {u n p Q e w : ℕ}

/-- The worker already allows for all the pointers and the untruncated
quota. Enlarge only the operand width for the raw signed input. -/
def window (u n p Q w : ℕ) : Window :=
  let W := R.window u n (p.size + Q.size + 1)
  { W with width := W.width + ParityRows.width u n w }

theorem ceiling_le (pos : 0 < u) :
    BucketDraw.ceiling u n Q p ≤ (window u n p Q w).hi := by
  let I : FlexBucket.Batch u n (k u) :=
    ⟨p, Q, fun _ _ => false, fun _ => false, fun _ _ => false⟩
  have a : 512 + out u n p + 2*u*u + Q + n ≤ (window u n p Q w).hi :=
    I.address_fit ⟨pos, rfl⟩
  have := Nat.mul_le_mul_left (2*u) pos
  unfold BucketDraw.ceiling
  omega

theorem fits_draw (pos : 0 < u) (high : 258 ≤ p) :
    BucketDraw.Room (window u n p Q w) u n Q p := by
  have le := ceiling_le (n := n) (p := p) (Q := Q) (w := w) pos
  refine ⟨high, le_trans ?_ le, (Nat.size_le_size le).trans ?_⟩
  · rw [BucketDraw.ceiling, out_eq]
    omega
  · change (window u n p Q w).hi.size ≤
      16 + (window u n p Q w).hi.size + ParityRows.width u n w
    omega

theorem fits_rows (pos : 0 < u) : l u n p ≤ (window u n p Q w).hi := by
  apply le_trans _ (ceiling_le pos)
  unfold BucketDraw.ceiling out j h r
  have := Nat.zero_le ((2:ℕ)^k u)
  omega

theorem widen {W V : Window} {t : Text} {m z : Memory} {a : ℕ}
    (eq : W.hi = V.hi) (wide : W.width ≤ V.width) (path : Steps W t m z a) :
    Steps V t m z a := by
  intro s hm
  obtain ⟨v, hv, pc, live, trace⟩ := path s hm
  refine ⟨v, hv, pc, live, ?_⟩
  intro P ok place L lim
  have span := trace P ok place L lim
  have more : (W.env L).width ≤ (V.env L).width := by
    simp only [Window.env, eq]
    omega
  have cost : W.unit L ≤ V.unit L := by
    rw [MatVec.price_eq, MatVec.price_eq, eq]
    gcongr
  exact ⟨span.run, span.prefix.mono eq.le more,
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cost) _)⟩

/-- The last argument is an emitted count or any upper bound on it. -/
def fuel (u n e : ℕ) := (u+e+1) * (260*(n+1)*(u.size+1))

/-- Explicit polynomial in the rank and the binary widths of row count,
addresses, quota, signed entries and host program length. -/
def width (u n p Q w L : ℕ) :=
  16 + 64*(n + u.size + (p.size + Q.size + 1) + 1) + u.size + n.size + w + L.size

def price (u n p Q w L : ℕ) := BucketDraw.logPrice (width u n p Q w L)

def cost (u n p Q w L e : ℕ) := fuel u n e * price u n p Q w L

theorem unit_le (u n p Q w L : ℕ) :
    (window u n p Q w).unit L ≤ price u n p Q w L := by
  have le : (window u n p Q w).hi.size ≤ 64*(n + u.size + (p.size + Q.size + 1) + 1) :=
    Width.width u n _
  have addr : (max (window u n p Q w).hi L).size ≤ width u n p Q w L := by
    unfold width
    rcases le_total (window u n p Q w).hi L with a|a
    · rw [max_eq_right a]; omega
    · rw [max_eq_left a]; omega
  have word : (window u n p Q w).width ≤ width u n p Q w L := by
    change 16 + (window u n p Q w).hi.size + ParityRows.width u n w ≤ _
    unfold width ParityRows.width
    omega
  rw [MatVec.price_eq, price, BucketDraw.logPrice]
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ addr) _)
    (Nat.pow_le_pow_left ?_ _)
  change (window u n p Q w).width + (max (window u n p Q w).hi L).size + 2 + 1 ≤ _
  omega

def tailFuel (u n e : ℕ) := ParityRows.ticks u n + R.coreSteps u n (k u) e

theorem fuel_le (pos : 0 < u) (e : ℕ) :
    BucketDraw.ticks u n + tailFuel u n e ≤ fuel u n e := by
  have a := BucketDraw.ticks_le u n
  have b := FlexBucket.steps_bound (n := n) (k := k u) ⟨pos, rfl⟩ e
  have c := BucketDraw.k_size pos
  rw [len] at a
  rw [tailFuel, ParityRows.rate, fuel, ← c]
  generalize k u = d at *
  ring_nf at a b ⊢
  omega

theorem fuel_mono (le : e ≤ Q) : fuel u n e ≤ fuel u n Q := by
  unfold fuel
  gcongr

theorem cost_mono {L : ℕ} (le : e ≤ Q) :
    cost u n p Q w L e ≤ cost u n p Q w L Q :=
  Nat.mul_le_mul_right _ (fuel_mono le)

theorem charge_le {a L : ℕ} (le : a ≤ fuel u n e) :
    (window u n p Q w).unit L * a ≤ cost u n p Q w L e := by
  rw [cost, Nat.mul_comm]
  exact Nat.mul_le_mul le (unit_le ..)

#print axioms window
#print axioms widen
#print axioms unit_le
#print axioms fuel_le
#print axioms charge_le

end CVPRelease.BucketJoint
