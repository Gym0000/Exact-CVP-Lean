import ExactCVP.ReleaseMovePriceLocal

/-!
# The issued branch

The rectangular maximum is taken at the original rank. Its second parameter
bounds the basis wire length plus the tape height, including for plans that
are never issued. Only the binary widths of the two data addresses enter
the rate proof for the decoder.
-/

namespace CVPRelease.MovePrice

open Spec (Basis svpBits)
open MatVec (Mat)
open LinftySVP.Algorithm (Program bits)
open CVP.Parameters (Cost HasRate)
open InputBounds (W W_rate)
open LinkRate (const_rate scale_rate mul_zero_rate rank_rate length_rate)
open QueryRAM (tableBits)

variable {m n h u L p : ℕ} {B : Basis m n} {M : Mat m n} {e : ℤ}
  {F U : Cost} {ρ : ℝ}

/-- Widths for the original denominator, rebased integer table and tape change. -/
def payload : Cost := fun _ L => L + GramRebase.stageWidth L + W L + 17

theorem payload_rate : HasRate payload 0 :=
  ((length_rate.add GramRebase.stage_rate).add W_rate).add (const_rate 17)

theorem Bounds.payload_le (b : Bounds B M e h u L) :
    bits e + tableBits M + h + 17 ≤ payload n L :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add b.den b.table) b.height) _

theorem hostPoly_mono {a a' pc m m' n w w' f f' : ℕ}
    (ha : a ≤ a') (hm : m ≤ m') (hw : w ≤ w') (hf : f ≤ f') :
    Issued.hostPoly a pc m n w f ≤ Issued.hostPoly a' pc m' n w' f' := by
  simp only [Issued.hostPoly, QueryRAM.pricePoly, Issued.setupPoly, Issued.addressPoly,
    Issued.lengthPoly, QueryRAM.wirePoly, QueryRAM.tickPoly, QueryRAM.wordPoly]
  gcongr

def hostBudget (F : Cost) (pc : ℕ) : Cost := fun n L =>
  Issued.hostPoly (F n L) pc.size L n (payload n L) (W L + 1)

theorem hostBudget_rate (hf : HasRate F 0) (pc : ℕ) : HasRate (hostBudget F pc) 0 := by
  have word : HasRate (fun n L => QueryRAM.wordPoly L n (payload n L)) 0 :=
    (((scale_rate 2 payload_rate).add rank_rate).add length_rate).add (const_rate 1)
  have cells := mul_zero_rate length_rate rank_rate
  have count := (const_rate 2).add (scale_rate 2 cells)
  have len : HasRate (fun n L => Issued.lengthPoly L n (payload n L)) 0 :=
    (mul_zero_rate ((scale_rate 2 word).add (const_rate 2)) count).add (const_rate 1)
  have addr : HasRate (fun n L => Issued.addressPoly (F n L) pc.size L n (payload n L)) 0 :=
    (((hf.add (const_rate pc.size)).add len).add (mul_zero_rate (scale_rate 2 len) len)).add
      (const_rate 142)
  have tick := (const_rate 9).add (mul_zero_rate cells
    (((const_rate 43).add (scale_rate 11 rank_rate)).add (scale_rate 12 word)))
  have wireTime := (tick.add (const_rate 16)).add
    (mul_zero_rate count ((const_rate 26).add (scale_rate 15 word)))
  exact (blockPrice_rate addr word wireTime).add
    (blockPrice_rate addr (W_rate.add (const_rate 1)) (const_rate 12))

theorem Bounds.host_le (b : Bounds B M e h u L) (hp : p.size ≤ F n L) (pc : ℕ) :
    Issued.hostPoly p.size pc.size m n (bits e + tableBits M + h + 17) (h+1) ≤
      hostBudget F pc n L :=
  hostPoly_mono hp b.rows b.payload_le (Nat.add_le_add_right b.height _)

/-- A bound on values obtained from a width bound. Its own width costs one extra bit. -/
def address (F : Cost) : Cost := fun n L => 2 ^ F n L

theorem address_bits (hf : HasRate F 0) : SvcRate.SmallBits (address F) :=
  (hf.add (const_rate 1)).mono fun _ _ => Nat.size_pow.le

theorem address_le (hp : p.size ≤ F n L) : p ≤ address F n L :=
  (Nat.size_le.mp hp).le

theorem source_size {l : ℕ} (hp : (Issued.frontier p l).size ≤ F n L) :
    p.size ≤ F n L :=
  (Nat.size_le_size ((IssuedClip.before_table p l).trans (Nat.le_add_right ..))).trans hp

/-- The extra 137 instructions precede the decoder inside the issued branch. -/
noncomputable def decoderBudget (S : Program) (U F : Cost) (pc : ℕ) : Cost :=
  SvcRate.queryPrice S U (address F) (address F) (fun _ _ => pc+137) parameter

theorem decoderBudget_rate (hu : HasRate U ρ) (hf : HasRate F 0) (S : Program) (pc : ℕ) :
    HasRate (decoderBudget S U F pc) (max 0 ρ) :=
  SvcRate.queryPrice_rate (le_max_left ..) (address_bits hf) (address_bits hf)
    (LinkRate.addressBits_rate (const_rate (pc+137))) parameter_rate (hu.raise (le_max_right ..)) S

/-- Increasing the query parameter enlarges a finite set of lengths. This
inequality uses no comparison between two evaluations of the supplied clock. -/
theorem Bounds.cap_le (b : Bounds B M e h u L) (U : Cost) :
    Rect.queryCap U n ((svpBits B).length + h) ≤ Rect.queryCap U n (parameter n L) :=
  SvcRate.queryCap_mono U n b.parameter_le

theorem Bounds.decoder_le (b : Bounds B M e h u L)
    (hp : (Issued.frontier p (SvcRate.queryWidth ((svpBits B).length + h))).size ≤ F n L)
    (S : Program) (U : Cost) (pc : ℕ) :
    let k := (svpBits B).length + h
    let l := SvcRate.queryWidth k
    Decode.price (Issued.frontier p l) p (pc+137) S.length l (Rect.queryCap U n k) ≤
      decoderBudget S U F pc n L :=
  SvcRate.price_mono (address_le hp) (address_le (source_size hp)) le_rfl le_rfl
    b.wire_le (b.cap_le U)

noncomputable def issuedBudget (S : Program) (U F : Cost) (pc : ℕ) : Cost := fun n L =>
  hostBudget F pc n L + decoderBudget S U F pc n L

theorem issuedBudget_rate (hu : HasRate U ρ) (hf : HasRate F 0) (S : Program) (pc : ℕ) :
    HasRate (issuedBudget S U F pc) (max 0 ρ) :=
  ((hostBudget_rate hf pc).raise (le_max_left ..)).add (decoderBudget_rate hu hf S pc)

theorem Bounds.issued_le (b : Bounds B M e h u L)
    (hp : (Issued.frontier p (SvcRate.queryWidth ((svpBits B).length + h))).size ≤ F n L)
    (S : Program) (U : Cost) (pc : ℕ) :
    Issued.allowance S U B M e h p pc ≤ issuedBudget S U F pc n L :=
  Nat.add_le_add (b.host_le (source_size hp) pc) (b.decoder_le hp S U pc)

#print axioms payload_rate
#print axioms Bounds.payload_le
#print axioms hostPoly_mono
#print axioms hostBudget_rate
#print axioms Bounds.host_le
#print axioms address_bits
#print axioms address_le
#print axioms source_size
#print axioms Bounds.cap_le
#print axioms decoderBudget_rate
#print axioms Bounds.decoder_le
#print axioms issuedBudget_rate
#print axioms Bounds.issued_le

end CVPRelease.MovePrice
