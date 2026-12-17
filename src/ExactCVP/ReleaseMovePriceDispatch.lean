import ExactCVP.ReleaseMovePriceIssued

/-! # Clipping and the maximum over dispatch branches -/

namespace CVPRelease.MovePrice

open Spec (Basis svpBits)
open MatVec (Mat)
open LinftySVP.Algorithm (Program bits)
open CVP.Parameters (Cost HasRate)
open InputBounds (W W_rate)
open LinkRate (const_rate scale_rate mul_zero_rate rank_rate length_rate addressBits_rate)
open IssuedClip (askPC endPC width feeBound)

variable {m n h u L p o : ℕ} {B : Basis m n} {M : Mat m n} {e : ℤ}
  {F G U : Cost} {ρ : ℝ}

theorem max_rate (hf : HasRate F ρ) (hg : HasRate G ρ) :
    HasRate (fun n L => max (F n L) (G n L)) ρ :=
  (hf.add hg).mono fun _ _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

/-- Includes the reply cap even when the change and multiplier are small. -/
def clipWidth : Cost := fun n L => width (payload n L) (W L+1) (wire n L)

theorem clipWidth_rate : HasRate clipWidth 0 :=
  max_rate (W_rate.add (const_rate 1)) (max_rate payload_rate (SvcRate.cap_rate wire_rate))

theorem Bounds.clipWidth_le (b : Bounds B M e h u L) :
    width (bits e + QueryRAM.tableBits M + h + 17) (h+1)
      (SvcRate.queryWidth ((svpBits B).length + h)) ≤ clipWidth n L :=
  max_le_max (Nat.add_le_add_right b.height _)
    (max_le_max b.payload_le (ShortBits.cap_mono b.wire_le))

theorem clipTicks_rate :
    HasRate (fun n L => IssuedClip.budget (clipWidth n L) L n (W L)) 0 := by
  simp only [IssuedClip.budget_eq]
  have sq := mul_zero_rate (scale_rate 10 rank_rate) rank_rate
  have ops := (((sq.add (scale_rate 72 rank_rate)).add (const_rate 90)).add
    (scale_rate 24 clipWidth_rate)).add (scale_rate 12 (addressBits_rate rank_rate))
  exact (ops.add (mul_zero_rate length_rate ((scale_rate 10 rank_rate).add
    (const_rate 23)))).add (scale_rate 5 W_rate)

theorem feeBound_mono {a a' w w' m' u' : ℕ}
    (ha : a ≤ a') (hw : w ≤ w') (hm : m ≤ m') (hu : u ≤ u') :
    feeBound a w m n u ≤ feeBound a' w' m' n u' := by
  have := Nat.size_le_size hm
  simp only [feeBound, IssuedClip.budget_eq]
  gcongr

def clipBudget (F : Cost) (pc sz : ℕ) : Cost := fun n L =>
  feeBound (F n L + 5*wire n L + pc.size + sz.size + 16) (clipWidth n L) L n (W L)

theorem clipBudget_rate (hf : HasRate F 0) (pc sz : ℕ) : HasRate (clipBudget F pc sz) 0 := by
  have addr := (((hf.add (scale_rate 5 wire_rate)).add (const_rate pc.size)).add
    (const_rate sz.size)).add (const_rate 16)
  have words := (((scale_rate 12 clipWidth_rate).add (scale_rate 6 (addressBits_rate rank_rate))).add
    (addressBits_rate length_rate)).add (scale_rate 2 W_rate)
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 addr)).add
    (SvcRate.pow_rate ((words.add addr).add (const_rate 6)) 2)) clipTicks_rate

theorem Bounds.clipFee_le (b : Bounds B M e h u L) (hp : p.size ≤ F n L) (pc sz : ℕ) :
    let l := SvcRate.queryWidth ((svpBits B).length + h)
    let w := width (bits e + QueryRAM.tableBits M + h + 17) (h+1) l
    IssuedClip.fee p l (endPC pc sz) w m n u ≤ clipBudget F pc sz n L := by
  intro l w
  have hl : l.size ≤ wire n L := (size_le_self l).trans b.wire_le
  refine (IssuedClip.fee_bound ..).trans (feeBound_mono ?_ b.clipWidth_le b.rows b.radius)
  gcongr

noncomputable def allowanceBudget (S : Program) (U F : Cost) (pc : ℕ) : Cost := fun n L =>
  issuedBudget S U F pc n L + clipBudget F pc S.length n L

theorem allowanceBudget_rate (hu : HasRate U ρ) (hf : HasRate F 0) (S : Program) (pc : ℕ) :
    HasRate (allowanceBudget S U F pc) (max 0 ρ) :=
  (issuedBudget_rate hu hf S pc).add ((clipBudget_rate hf pc S.length).raise (le_max_left ..))

theorem Bounds.allowance_le (b : Bounds B M e h u L)
    (hp : (Issued.frontier p (SvcRate.queryWidth ((svpBits B).length + h))).size ≤ F n L)
    (S : Program) (U : Cost) (pc : ℕ) :
    IssuedClip.allowance S U B M e h p pc u ≤ allowanceBudget S U F pc n L :=
  Nat.add_le_add (b.issued_le hp S U pc) (b.clipFee_le (source_size hp) pc S.length)

/-- Separate width bounds for the end of the service bank and the caller's output. -/
noncomputable def dispatchBudget (S : Program) (U F G : Cost) (pc : ℕ) : Cost := fun n L =>
  max (skipBudget G pc S.length n L)
    (10 + (askPC pc).size + allowanceBudget S U F (askPC pc) n L)

theorem dispatchBudget_rate (hu : HasRate U ρ) (hf : HasRate F 0) (hg : HasRate G 0)
    (S : Program) (pc : ℕ) : HasRate (dispatchBudget S U F G pc) (max 0 ρ) :=
  max_rate ((skipBudget_rate hg pc S.length).raise (le_max_left ..))
    (((const_rate (10 + (askPC pc).size)).raise (le_max_left ..)).add
      (allowanceBudget_rate hu hf S (askPC pc)))

theorem Bounds.dispatchPrice_le (b : Bounds B M e h u L)
    (hp : (Issued.frontier p (SvcRate.queryWidth ((svpBits B).length + h))).size ≤ F n L)
    (ho : o.size ≤ G n L) (S : Program) (U : Cost) (pc : ℕ) :
    IssuedClip.dispatchPrice S U B M e h p pc o u ≤ dispatchBudget S U F G pc n L :=
  max_le_max (skipPrice_le ho pc S.length false)
    (Nat.add_le_add_left (b.allowance_le hp S U (askPC pc)) _)

theorem Bounds.serviceCost_le (b : Bounds B M e h u L) (hp : p.size ≤ F n L)
    (ho : o.size ≤ G n L) (S : Program) (U : Cost) (pc : ℕ) :
    MoveOne.serviceCost S U B M e p h pc o u ≤
      dispatchBudget S U (bankBits F) G (pc+355) n L :=
  b.dispatchPrice_le (p := MoveOne.p p m n h) (b.limit_size hp) ho S U (pc+355)

#print axioms max_rate
#print axioms clipWidth_rate
#print axioms Bounds.clipWidth_le
#print axioms clipTicks_rate
#print axioms feeBound_mono
#print axioms clipBudget_rate
#print axioms Bounds.clipFee_le
#print axioms allowanceBudget_rate
#print axioms Bounds.allowance_le
#print axioms dispatchBudget_rate
#print axioms Bounds.dispatchPrice_le
#print axioms Bounds.serviceCost_le

end CVPRelease.MovePrice
