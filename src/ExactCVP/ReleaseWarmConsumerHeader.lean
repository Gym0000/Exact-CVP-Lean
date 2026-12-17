import ExactCVP.ReleaseWarmConsumerRequest

/-!
# A uniform price for the two concrete 24-instruction headers

The seven pointer widths include the selected base before the arithmetic
that advances it to the scoring matrix. The other ten words include the
actual common denominator fetched from the selected high slice.
-/

namespace CVPRelease.WarmConsumer

open LinftySVP.Algorithm (State bits addressBits)
open CVP.Parameters (Schedule Cost HasRate Fits labels cold hot gamma)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes)
open ReleaseImage (Source current hotArgs)
open ListHeaders (Side Call)
open TapeRAM (Tape unitPrice)
open HotPair (listPC)
open TrialTable (coldPairs hotPairs)
open LinkRate (const_rate scale_rate mul_zero_rate)

variable {m n p f J F pc d L : ℕ} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {w : Tape n} {c : Schedule}
  {u q : Grid.Width} {side : Side} {z : State}
  {cap listTime : Cost} {ρ δ : ℝ}

/-- The two entry PCs refer to the same setup exit. The intervening left
slot includes its own header, its full hot text, and the frame operations. -/
theorem offsets (pc : ℕ) :
    listPC .left pc + 24 = pc + 85 ∧ listPC .right pc + 24 = pc + 10575 := by
  refine ⟨rfl, ?_⟩
  rw [listPC, HotFrames.rightPC, ListInvoke.warm_length, Nat.add_assoc, Nat.add_assoc]
  rfl

/-- A single allowance for the PC increments, including the 820 setup instructions. -/
def digits (cap : Cost) : Cost := fun n L => cap n L + 15

theorem digits_rate (h : HasRate cap 0) : HasRate (digits cap) 0 :=
  h.add (const_rate 15)

theorem site_size {k : ℕ} (small : pc.size ≤ d) (step : k ≤ 820) (side : Side) :
    (listPC side (pc+k) + 24).size ≤ d + 15 := by
  have le : listPC side (pc+k) + 24 ≤ pc + 11395 := by
    cases side
    · rw [(offsets _).1]
      omega
    · rw [(offsets _).2]
      omega
  apply (Nat.size_le_size le).trans
  exact ScalarBounds.size_add (a := d+14) (small.trans (Nat.le_add_right ..))
    ((by decide : Nat.size 11395 ≤ 14).trans (Nat.le_add_left ..))

/-- Size of the seven scalar arguments copied after the two dimensions.
Only the movement count is copied, and it is the full count at 105. -/
theorem scalar_bounds (h : Source c A t x us z)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c) (J : ℕ) :
    HotPair.Scalars (hotArgs c n us.length J u q) (TrialStock.width n (cvpBits A t).length) := by
  let L := (cvpBits A t).length
  have num := TrialStock.accepted_bits h.stock.full x t (cold c n) hu
  have den := TrialStock.accepted_bits h.stock.full x t (hot c n) hq
  have wire : 2 * InputBounds.W L ≤ TrialStock.width n L := (TrialStock.room n L).wire
  have small : InputBounds.W L ≤ TrialStock.width n L := by omega
  have nested := GridArgs.nested c n
  have tags : (labels c n).size ≤ InputBounds.W L :=
    (Setup.size_self _).trans ((show labels c n ≤ n by omega).trans
      (h.stock.inputs.original.cols.trans (InputBounds.length_le_W L)))
  have count := h.stock.port 105 (by decide)
  have split := h.stock.port 120 (by decide)
  have exponent := h.stock.port 123 (by decide)
  rw [h.stock.moves.full] at count
  rw [h.stock.moves.counters.upper] at split
  rw [h.stock.moves.counters.hotTable] at exponent
  refine ⟨count, split, exponent, den.1.trans small, den.2.trans small, ?_, num.2.trans small⟩
  change (labels c n * u.1).size ≤ TrialStock.width n L
  apply (ScalarBounds.size_mul tags num.1).trans
  rw [← two_mul]
  exact wire

/-- The load uses the denominator of the selected shifted target. -/
theorem scale_size (h : Source c A t x us z) (w : Tape n) (side : Side) :
    (side.view f (current A x) t w).D.size ≤ TrialStock.width n (cvpBits A t).length := by
  have pair := h.stock.inputs.targets.warm w
  have small := (TrialStock.room n (cvpBits A t).length).wire
  apply (Twice.denominator_bits (current A x) (side.query (current A x) t w)).trans
  have le : InputBounds.W (cvpBits A t).length ≤ TrialStock.width n (cvpBits A t).length := by
    omega
  cases side
  · exact pair.1.length.trans le
  · exact pair.2.length.trans le

/-- Charge the actual width expression, including both occurrences of the
selected address before and after the pointer arithmetic. -/
theorem width_le (h : Source c A t x us z)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c)
    (lay : Layout (request c A t x us u q w p f side) F
      (side.view f (current A x) t w).columns (side.cache f m n))
    (cursor : F.size ≤ d) :
    ListHeaders.width m n (args c n us.length J u q p f F m side)
      (side.view f (current A x) t w) ≤ 7*d + 10*TrialStock.width n (cvpBits A t).length := by
  have small {i k : ℕ} (hi : i+k ≤ F) : i.size ≤ d :=
    (Nat.size_le_size (Nat.le_of_add_right_le hi)).trans cursor
  have wire : p.size ≤ d := small lay.fieldsEnd
  have moves : (CanonRows.nextFree p m n).size ≤ d := small lay.movesEnd
  have cache := small lay.cacheEnd
  have target : (side.view f (current A x) t w).target.size ≤ d := small lay.targetEnd
  have columns := small lay.columnsEnd
  have base : (side.base f m n).size ≤ d :=
    (Nat.size_le_size (Nat.le_add_right (side.base f m n) (2*(m*n+m)))).trans (small lay.matrixEnd)
  have rows := h.stock.port 241 (by decide)
  have cols := h.stock.port 240 (by decide)
  rw [h.stock.canonical.rows, Setup.bits_nat] at rows
  rw [h.stock.canonical.rank, Setup.bits_nat] at cols
  have scale := scale_size (f := f) h w side
  obtain ⟨count, split, exponent, num, den, tol, div⟩ := scalar_bounds h hu hq J
  simp only [ListHeaders.width, ListHeaders.copyWidth, args, Side.args, HotPair.atFree]
  omega

/-- A public rate-zero charge for a single header, in the original n and L. -/
def headerTime (cap : Cost) : Cost := fun n L =>
  unitPrice (7 * digits cap n L + 10 * TrialStock.width n L) (digits cap n L) * 24

def time (cap listTime : Cost) : Cost := fun n L => headerTime cap n L + listTime n L

theorem header_rate (h : HasRate cap 0) : HasRate (headerTime cap) 0 := by
  have hd := digits_rate h
  have words := (scale_rate 7 hd).add (scale_rate 10 TrialStock.width_rate)
  have sq := SvcRate.pow_rate ((words.add hd).add (const_rate 3)) 2
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 hd)).add sq) (const_rate 24)

theorem time_rate (fit : Fits c ρ δ) (h : HasRate cap 0) (ht : HasRate listTime (1-gamma c)) :
    HasRate (time cap listTime) (1-gamma c) :=
  ((header_rate h).raise (by linarith only [fit.gamma_bounds.2])).add ht

theorem header_price (h : Source c A t x us z)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c)
    (lay : Layout (request c A t x us u q w p f side) F
      (side.view f (current A x) t w).columns (side.cache f m n))
    (front : F.size ≤ digits cap n (cvpBits A t).length)
    (loc : (pc+24).size ≤ digits cap n (cvpBits A t).length) :
    ListHeaders.price side.variant m n (args c n us.length J u q p f F m side)
      (side.view f (current A x) t w) pc ≤ headerTime cap n (cvpBits A t).length := by
  have width := width_le (J := J) h hu hq lay front
  have addr : addressBits (max F (pc+24)) ≤ digits cap n (cvpBits A t).length := by
    rcases le_total F (pc+24) with le | le
    · rw [max_eq_right le]
      exact loc
    · rw [max_eq_left le]
      exact front
  rw [ListHeaders.price, side.duration]
  change unitPrice _ (addressBits (max F (pc+24))) * 24 ≤ _
  unfold headerTime unitPrice
  gcongr

#print axioms offsets
#print axioms digits
#print axioms digits_rate
#print axioms site_size
#print axioms scalar_bounds
#print axioms scale_size
#print axioms width_le
#print axioms headerTime
#print axioms time
#print axioms header_rate
#print axioms time_rate
#print axioms header_price

end CVPRelease.WarmConsumer
