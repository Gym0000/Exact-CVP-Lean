import ExactCVP.ReleaseJoinEnvelopeInputs

/-!
# A common unit of time, fuel and allocation

Each dimension and each binary input width may have its own rate-zero
bound. The polynomial below takes any common upper bound on these numbers.
In particular it never takes a list length or free pointer as a dimension.
-/

namespace CVPRelease.JoinEnvelope

open CVP.Parameters (Cost HasRate Schedule constant_one)
open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured (At)
open GroupGate (Data Input)
open LinkRate (const_rate scale_rate mul_zero_rate)

variable {m n b len : ℕ} {D : Data m n} {s : Memory}

/-- Only original dimensions, binary address and length widths, and signed data. -/
structure Sizes (D : Data m n) (len b : ℕ) : Prop where
  rows : m ≤ b
  rank : n ≤ b
  pointer : D.p.size ≤ b
  left : D.u.size ≤ b
  right : D.v.size ≤ b
  program : len.size ≤ b
  entries : Incoming D b

/-- A placed caller pays for the return PC through the host's binary length. -/
theorem placement {P : Program} {pc : ℕ} (pl : At P pc (GroupGate.jointProgram pc)) :
    pc + 770 ≤ P.length ∧ pc.size ≤ P.length.size ∧ (pc + 770).size ≤ P.length.size := by
  have lt : 769 < (GroupGate.jointProgram pc).length := by
    rw [GroupGate.joint_length]
    decide
  have h : pc + 770 ≤ P.length := by
    by_contra! bad
    have eq := pl 769 lt
    rw [List.getElem?_eq_none (by omega)] at eq
    exact (Nat.not_le.mpr lt) (List.getElem?_eq_none_iff.mp eq.symm)
  exact ⟨h, Nat.size_le_size (by omega), Nat.size_le_size h⟩

/-- No fit assumption is needed to price the quota word. -/
theorem limit_bits (c : Schedule) (n : ℕ) : (Meter.limit c n).size ≤ n + 10 := by
  apply Nat.size_le.mpr
  rw [Meter.limit, pow_add, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
    (by decide : 512 < 2^10) (by positivity)

def binary (b : ℕ) := 1024 * (b + 3)
def steps (b : ℕ) := 260 * (b+1) * (b+1) + (28 + GroupBuild.rate b b)

/-- A quartic polynomial in the common width and dimension bound. -/
def unitCost (b : ℕ) :=
  let a := binary b
  steps b * (1 + 3*a + Nat.pow (2*a + 3) 2) + reserve b b

/-- Costs are indexed by original rank and original wire length. -/
def Unit (B : Cost) : Cost := fun N L => unitCost (B N L)

theorem rate_mono (hm : m ≤ b) (hn : n ≤ b) : GroupBuild.rate m n ≤ GroupBuild.rate b b := by
  unfold GroupBuild.rate
  gcongr

theorem steps_le (d : Sizes D len b) :
    D.joinRate + (28 + GroupBuild.rate m n) ≤ steps b :=
  Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 260 (Nat.succ_le_succ d.rank))
      (Nat.succ_le_succ d.left))
    (Nat.add_le_add_left (rate_mono d.rows d.rank) _)

theorem widths_le (h : Input D s) (d : Sizes D len b) :
    BucketJoint.width D.u n D.p D.Q (ParityRows.magnitudeWidth D.xs.get) len ≤ binary b ∧
    D.wordWidth (D.width s) ≤ binary b ∧ D.addrWidth len ≤ binary b := by
  obtain ⟨w,x⟩ := widths h d.entries
  change D.width s ≤ b at w
  have q : D.Q.size ≤ n + 10 := limit_bits D.c n
  have ns : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := d.rank
  have hp := d.pointer
  have hu := d.left
  have hv := d.right
  have hl := d.program
  unfold BucketJoint.width Data.wordWidth Data.addrWidth Data.scale binary
  omega

theorem price_le (h : Input D s) (d : Sizes D len b) :
    BucketJoint.price D.u n D.p D.Q (ParityRows.magnitudeWidth D.xs.get) len ≤
      BucketDraw.logPrice (binary b) ∧
    D.price (D.width s) len ≤ BucketDraw.logPrice (binary b) := by
  obtain ⟨x, word, addr⟩ := widths_le h d
  constructor
  · unfold BucketJoint.price BucketDraw.logPrice
    gcongr
  · unfold Data.price BucketDraw.logPrice
    exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem polynomial_le (h : Input D s) (d : Sizes D len b) :
    D.polynomial s len ≤ unitCost b := by
  obtain ⟨worker,gate⟩ := price_le h d
  refine le_trans ?_ (Nat.le_add_right ..)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (steps_le d))
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ worker) (Nat.mul_le_mul_left _ gate)

theorem steps_unit (b : ℕ) : steps b ≤ unitCost b := by
  have pos : 0 < BucketDraw.logPrice (binary b) := by unfold BucketDraw.logPrice; omega
  exact (Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right ..)

theorem reserve_unit (hm : m ≤ b) (hn : n ≤ b) : reserve m n ≤ unitCost b := by
  refine le_trans ?_ (Nat.le_add_left ..)
  unfold reserve
  omega

/-- All three bounds hold simultaneously for one size certificate. -/
theorem bounds (h : Input D s) (d : Sizes D len b) :
    D.jointCharge s len ≤ (Meter.limit D.c n + D.u + D.v + 1) * unitCost b ∧
    D.jointFuel ≤ (Meter.limit D.c n + D.u + D.v + 1) * unitCost b ∧
    ∀ a, D.next a ≤ D.p + (Meter.limit D.c n + D.u + D.v + 1) * unitCost b :=
  ⟨Nat.mul_le_mul_left _ (polynomial_le h d),
    D.fuel_bound.trans (Nat.mul_le_mul_left _ ((steps_le d).trans (steps_unit b))),
    fun a => (next_le h.layout.pos a).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (reserve_unit d.rows d.rank)) _)⟩

theorem build_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun N L => GroupBuild.rate (B N L) (B N L)) 0 := by
  have x := ((mul_zero_rate hb ((scale_rate 20 hb).add (const_rate 42))).add
    (scale_rate 21 hb)).add (const_rate 61)
  have y := ((const_rate 25).add (scale_rate 12 hb)).add
    (mul_zero_rate hb ((scale_rate 10 hb).add (const_rate 27)))
  exact (((const_rate 38).add x).add y).add (scale_rate 65 (hb.add constant_one))

theorem Unit_rate {B : Cost} (hb : HasRate B 0) : HasRate (Unit B) 0 := by
  have time := (mul_zero_rate (scale_rate 260 (hb.add constant_one)) (hb.add constant_one)).add
    ((const_rate 28).add (build_rate hb))
  have width := scale_rate 1024 (hb.add (const_rate 3))
  have price := (constant_one.add (scale_rate 3 width)).add
    (SvcRate.pow_rate ((scale_rate 2 width).add (const_rate 3)) 2)
  have space := ((scale_rate 2 hb).add (scale_rate 2 hb)).add (const_rate 9)
  exact (mul_zero_rate time price).add space

/-- Uniform quantifiers permit unrelated ranks and arbitrary histories at a
single pair of original size indices. -/
theorem uniform {B : Cost} (hb : HasRate B 0) :
    HasRate (Unit B) 0 ∧
    ∀ N L m n (D : Data m n) (s : Memory) (len : ℕ),
      Input D s → Sizes D len (B N L) →
      D.jointCharge s len ≤ (Meter.limit D.c n + D.u + D.v + 1) * Unit B N L ∧
      D.jointFuel ≤ (Meter.limit D.c n + D.u + D.v + 1) * Unit B N L ∧
      ∀ a, D.next a ≤ D.p + (Meter.limit D.c n + D.u + D.v + 1) * Unit B N L :=
  ⟨Unit_rate hb, fun _ _ _ _ _ _ _ h d => bounds h d⟩

end CVPRelease.JoinEnvelope
