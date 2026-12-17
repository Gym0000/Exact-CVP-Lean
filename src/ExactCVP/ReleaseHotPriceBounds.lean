import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseTrialTable
import ExactCVP.ReleaseRoundRun
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope

/-!
# One cached invocation at a moving frontier

The two cost arguments for placement are *binary widths*. The scalar
estimate first keeps the actual rectangular dimensions, then eliminates
the row count using the public wire. There is no bound on the number of
earlier invocations, the values of their outputs, or the host length.
-/

namespace CVPRelease.HotPrice

open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open InputBounds (W)
open CVP.Parameters (Cost HasRate)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open LinftySVP.Algorithm (addressBits)

variable {m n b F pc f c M L : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {U V R D : Cost}

/-- Exact additional allocation, in cells, including the two header guards. -/
def growth (m n : ℕ) := HotSetup.cells m n

theorem finish_eq (F m n : ℕ) : HotSetup.finish F m n = F + growth m n :=
  HotSetup.finish_add F m n

theorem advances (F m n : ℕ) : F + 6 ≤ HotSetup.finish F m n := by
  rw [finish_eq, growth, HotSetup.cells]
  omega

def allocation : Cost := fun n L => growth L n

theorem growth_le (hm : m ≤ L) (n : ℕ) : growth m n ≤ allocation n L := by
  unfold allocation growth HotSetup.cells
  gcongr

theorem allocation_rate : HasRate allocation 0 := by
  have r := rank_rate
  have l := length_rate
  have a := ((scale_rate 2 r).add (scale_rate 4 l)).add (scale_rate 9 ((mul_zero_rate l r).add l))
  exact (a.add (const_rate 4)).add (scale_rate 2
    (((mul_zero_rate r r).add (scale_rate 3 r)).add (const_rate 1)))

/-- Covers all data addresses through the returned cursor and all code
addresses through the return PC, both endpoints included. -/
def address (f c m n : ℕ) := f + c + m + 2*n + 16

def pointers (U V : Cost) : Cost := fun n L => address (U n L) (V n L) L n

theorem address_le (hf : F.size ≤ f) (hc : pc.size ≤ c) (hm : m ≤ M) (n : ℕ) :
    addressBits (max (HotSetup.finish F m n) (pc+820)) ≤ address f c M n := by
  have a : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have d : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  exact (HotSetup.address_bound F m n pc).trans (by unfold HotSetup.addresses address; omega)

theorem pointers_rate (hf : HasRate U 0) (hc : HasRate V 0) : HasRate (pointers U V) 0 :=
  (((hf.add hc).add length_rate).add (scale_rate 2 rank_rate)).add (const_rate 16)

/-- Executable arithmetic for the deployed polynomial with both caches enabled. -/
def amount (m n b A : ℕ) :=
  let l := m*n + m
  let w := (n+1)*(b+2)+1
  let d := (l+1)*w
  let g := d + (n+1)*(n+1) + (n+1)*(m+2*d) + 1
  let warm := 2 + (8*n+8 + (m*(78+16*n+12*((1+n*(b+2)+1)+w))+3)) +
    (13*n+122*l+145)
  let gram := 16*((n+1)*m) + n*(n+1)*(23*m+17) + 2*n*(10*m+24) +
    2*(n*n*(10*m+13) + n*(10*m+25)) + 95
  (1+3*A+Nat.pow (w+d+3*g+A+3) 2) * (44+warm+gram)

/-- Evaluate the exact deployed price with binary logarithms. -/
def quote (F m n b pc : ℕ) := amount m n b
  (ShortBits.width F + ShortBits.width pc + ShortBits.width m + 2*ShortBits.width n + 16)

theorem quote_eq (F m n b pc : ℕ) : quote F m n b pc = HotSetup.price true F m n b pc := by
  simp only [quote, ShortBits.width_eq, HotSetup.price_eq]
  rfl

/-- A scalar price in two address widths, dimensions and a wire-length cap. -/
def scalar (f c m n b : ℕ) := amount m n b (address f c m n)

theorem scalar_eq (f c m n b : ℕ) :
    scalar f c m n b = HotSetup.polynomial true m n b (address f c m n) := rfl

theorem scalar_le {B : ℕ} (hf : F.size ≤ f) (hc : pc.size ≤ c)
    (hm : m ≤ M) (hb : b ≤ B) (n : ℕ) :
    HotSetup.price true F m n b pc ≤ scalar f c M n B := by
  apply (HotSetup.price_bound ..).trans
  simp only [scalar_eq, address, HotSetup.polynomial, ↓reduceIte]
  gcongr

/-- Arbitrary histories may select different row counts and wire lengths. -/
theorem scalar_rate (hf : HasRate U 0) (hc : HasRate V 0) (hm : HasRate R 0)
    (hb : HasRate D 0) :
    HasRate (fun n L => scalar (U n L) (V n L) (R n L) n (D n L)) 0 := by
  have k := const_rate
  have r := rank_rate
  have a := ((((hf.add hc).add hm).add (scale_rate 2 r)).add (k 16))
  have l := (mul_zero_rate hm r).add hm
  have N := r.add (k 1)
  have f := hb.add (k 2)
  have w := (mul_zero_rate N f).add (k 1)
  have d := mul_zero_rate (l.add (k 1)) w
  have g := ((d.add (mul_zero_rate N N)).add (mul_zero_rate N (hm.add (scale_rate 2 d)))).add (k 1)
  have word := (((w.add d).add (scale_rate 3 g)).add a).add (k 3)
  have unit := ((k 1).add (scale_rate 3 a)).add (SvcRate.pow_rate word 2)
  have half := ((k 1).add (mul_zero_rate r f)).add (k 1)
  have row := ((k 78).add (scale_rate 16 r)).add (scale_rate 12 (half.add w))
  have clear := ((scale_rate 13 r).add (scale_rate 122 l)).add (k 145)
  have warm := ((k 2).add (((scale_rate 8 r).add (k 8)).add
    ((mul_zero_rate hm row).add (k 3)))).add clear
  have i := scale_rate 16 (mul_zero_rate N hm)
  have j := mul_zero_rate (mul_zero_rate r N) ((scale_rate 23 hm).add (k 17))
  have z := scale_rate 10 hm
  have h := mul_zero_rate (scale_rate 2 r) (z.add (k 24))
  have tail := (mul_zero_rate (mul_zero_rate r r) (z.add (k 13))).add
    (mul_zero_rate r (z.add (k 25)))
  have gram := (((i.add j).add h).add (scale_rate 2 tail)).add (k 95)
  exact mul_zero_rate unit (((k 44).add warm).add gram)

/-- The nominal price itself has rate zero when evaluated at varying
addresses. Only their binary sizes need have rate zero. -/
theorem price_rate (hf : SvcRate.SmallBits U) (hc : SvcRate.SmallBits V)
    (hm : HasRate R 0) (hb : HasRate D 0) :
    HasRate (fun n L => HotSetup.price true (U n L) (R n L) n (D n L) (V n L)) 0 :=
  (scalar_rate hf hc hm hb).mono fun n _ => scalar_le le_rfl le_rfl le_rfl le_rfl n

def fee (U V : Cost) : Cost := fun n L => scalar (U n L) (V n L) L n (W L)

theorem fee_rate (hf : HasRate U 0) (hc : HasRate V 0) : HasRate (fee U V) 0 :=
  scalar_rate hf hc length_rate InputBounds.W_rate

/-- Both replay and query lengths are measured against the unmodified input.
In particular, the price uses the entire new encoding including the target. -/
theorem replay_wire (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Tapes n) :
    let B := (replay A x n).basis
    let L := (cvpBits A t).length
    LinearIndependent ℚ B.col ∧ m ≤ L ∧ n ≤ L ∧
      (cvpBits B t).length ≤ W L ∧
      ∀ w, InputBounds.Target B (ActualTags.queries B t w).1 L ∧
        InputBounds.Target B (ActualTags.queries B t w).2 L := by
  have a := SpineBudget.before full t x
  exact ⟨(Greedy.replay_represents A x full n).independent, a.original.rows, a.original.cols,
    a.targets.direct.length, a.targets.warm⟩

theorem price_le (full : LinearIndependent ℚ A.col) (x : Tapes n)
    (hf : F.size ≤ U n (cvpBits A t).length) (hc : pc.size ≤ V n (cvpBits A t).length) :
    HotSetup.price true F m n (cvpBits (replay A x n).basis t).length pc ≤
      fee U V n (cvpBits A t).length := by
  obtain ⟨_,hm,_,len,_⟩ := replay_wire full t x
  exact scalar_le hf hc hm len n

#print axioms growth
#print axioms allocation
#print axioms address
#print axioms pointers
#print axioms amount
#print axioms quote
#print axioms quote_eq
#print axioms scalar
#print axioms fee
#print axioms price_rate
#print axioms fee_rate
#print axioms price_le

end CVPRelease.HotPrice
