import ExactCVP.ReleaseImageLocal
import ExactCVP.ReleaseTrialStock
import ExactCVP.ReleaseLinkRate

/-! # The direct frame and the fixed nineteen-instruction price -/
namespace CVPRelease.ColdConsumer

open LinftySVP.Algorithm (State Program addressBits)
open CVP.Parameters (Schedule Cost HasRate Fits cold labels alpha)
open ReleaseImage (Plan Valid Source actual current coldArgs coldView)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes)
open TrialStock (atReg)
open InputBounds (W)
open LinkRate (const_rate scale_rate mul_zero_rate)

variable {p : Plan} {c : Schedule} {ρ δ : ℝ} {grant time : Cost}
    {m n F pc : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {z s : State} {P Z : Program} {T : ℕ → ℕ} {q : Grid.Width}

/-- The caller consumes 38 cells before the list may allocate any of its grant. -/
def directCells (grant : Cost) : Cost := fun n L => 38 + grant n L

theorem directCells_rate (hg : HasRate (fun n L => (grant n L).size) 0) :
    HasRate (fun n L => (directCells grant n L).size) 0 :=
  ((FinishRate.max_rate (const_rate (38:ℕ).size) hg).add (const_rate 1)).mono
    fun n L => FinishRate.size_add 38 (grant n L)

/-- Seven addresses and the movement count fit the allocator bound.
The row and column counts, split, exponent, two unreduced grid words and
the canonical denominator fit the original wire allowance. -/
def headerWidth (p : Plan) (c : Schedule) : Cost :=
  fun n L => 8 * p.cap c n L + 7 * W L + 1

/-- The last PC used in the header tariff is the first PC of the spine. -/
def header (p : Plan) (c : Schedule) (P : Program) : Cost := fun n L =>
  let b := max (p.cap c n L) P.length.size
  (1 + 3*b + (headerWidth p c n L + b + 3)^2) * 19

/-- The worker price excludes the separately charged round push and pop. -/
def price (p : Plan) (c : Schedule) (P : Program) (time : Cost) : Cost :=
  fun n L => header p c P n L + time n L

theorem header_rate (hp : Valid p) (fit : Fits c ρ δ) (P : Program) :
    HasRate (header p c P) 0 := by
  have addr := hp.cap fit
  have width : HasRate (headerWidth p c) 0 :=
    ((scale_rate 8 addr).add (scale_rate 7 InputBounds.W_rate)).add (const_rate 1)
  have b := FinishRate.max_rate addr (const_rate P.length.size)
  have square := SvcRate.pow_rate ((width.add b).add (const_rate 3)) 2
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 b)).add square) (const_rate 19)

theorem price_rate (hp : Valid p) (fit : Fits c ρ δ) (P : Program)
    (ht : HasRate time (1-alpha c)) : HasRate (price p c P time) (1-alpha c) :=
  ((header_rate hp fit P).raise (sub_nonneg.mpr fit.alpha_lt_one.le)).add ht

theorem placed_index {code : Program} {i : ℕ} (site : Guest.Placed P pc code)
    (inside : i < code.length) : pc+i < P.length := by
  have fetch := site i inside
  by_contra! h
  rw [List.getElem?_eq_none h,List.getElem?_eq_getElem inside] at fetch
  contradiction

/-- The final instruction of the actual placed body must be present.
This works with arbitrary code on either side of the worker. -/
theorem placed_end (site : Guest.Placed P pc (ListInvoke.direct pc)) :
    pc + 19 + 10523 ≤ P.length := by
  have last : 10541 < (ListInvoke.direct pc).length := by
    rw [ListInvoke.direct_length]
    decide
  have inside := placed_index site last
  omega

/-- Translate between the stack frontier and the body frontier. The grant
can be exhausted exactly at the inclusive allocator limit. -/
theorem reservation (h : Source c A t x us z) (space : p.coldCells = directCells grant)
    (e : RoundStack.Start P (actual p c A t x z Z T) ListInvoke.direct pc F
      (actual p c A t x z Z T).growth.direct s) :
    let L := (cvpBits A t).length
    let r := actual p c A t x z Z T
    F + r.growth.direct = F + 38 + grant n L ∧
      F + 38 + grant n L ≤ r.top ∧ (F+38).size ≤ p.cap c n L ∧
      (F+38+grant n L).size ≤ p.cap c n L := by
  intro L r
  have eq : r.growth.direct = 38 + grant n L := congrFun (congrFun space n) L
  have room : F+38+grant n L ≤ r.top := e.room eq.ge
  have cap := (Nat.size_le_size room).trans (h.limit p Z T)
  exact ⟨by rw [eq,Nat.add_assoc],room,(Nat.size_le_size (Nat.le_add_right ..)).trans cap,cap⟩

/-- Size of all source words of the direct header. In particular the count
in 127 is bounded in binary, and the denominator is for the replay basis. -/
theorem header_width (h : Source c A t x us z)
    (mem : q ∈ TrialTable.coldPairs (current A x) c)
    (floor : atReg z.mem 212 ≤ F)
    (cap : (F+38).size ≤ p.cap c n (cvpBits A t).length) :
    ListHeaders.width m n (coldArgs c n F z.mem q) (coldView (current A x) t z.mem) ≤
      headerWidth p c n (cvpBits A t).length := by
  let L := (cvpBits A t).length
  have small (i : ℕ) (hi : atReg z.mem i ≤ atReg z.mem 212) :
      (atReg z.mem i).size ≤ p.cap c n L :=
    (Nat.size_le_size (hi.trans (floor.trans (Nat.le_add_right ..)))).trans cap
  obtain ⟨_,wire,matrix,target,_,moves,_,columns,_,cache⟩ := h.tower
  have ptr := small 239 ((Nat.le_add_right ..).trans wire)
  have mx := small 221 ((Nat.le_add_right ..).trans matrix)
  have tg := small 222 ((Nat.le_add_right ..).trans target)
  have mv := small 224 ((Nat.le_add_right ..).trans moves)
  have g := small 226 ((Nat.le_add_right ..).trans columns)
  have a := small 227 ((Nat.le_add_right ..).trans cache)
  have count := small 127 ((h.stock.count_le 127 (by decide)).2.trans
    ((Nat.le_add_right ..).trans columns))
  have src := InputBounds.input h.stock.full t
  have rows : m.size ≤ W L := (Setup.size_self m).trans (src.rows.trans (InputBounds.length_le_W L))
  have rank : n ≤ W L := src.cols.trans (InputBounds.length_le_W L)
  have cols := (Setup.size_self n).trans rank
  obtain ⟨lo,mid,hi⟩ := GridArgs.nested c n
  have split := (Setup.size_self (cold c n)).trans (lo.trans (mid.trans (hi.trans rank)))
  have exp := (Setup.size_self (n-labels c n)).trans ((Nat.sub_le ..).trans rank)
  obtain ⟨num,den⟩ := TrialStock.accepted_bits h.stock.full x t (cold c n) mem
  have scale : (Twice.inputDen (current A x) t).size ≤ W L :=
    (CacheRAM.wire_den _ _).2.trans h.stock.wire
  dsimp only [L] at ptr mx tg mv g a count rows cols split exp scale
  simp only [ListHeaders.width,ListHeaders.copyWidth,coldArgs,coldView,headerWidth,
    show LinftySVP.Algorithm.bits 0 = 0 from rfl, show LinftySVP.Algorithm.bits 1 = 1 from rfl]
  omega

/-- Unconditional header estimate. No list bill, sampling support, rate
hypothesis, or assumption on the original round PC enters this proof. -/
theorem header_le (h : Source c A t x us z) (space : p.coldCells = directCells grant)
    (mem : q ∈ TrialTable.coldPairs (current A x) c)
    (e : RoundStack.Start P (actual p c A t x z Z T) ListInvoke.direct pc F
      (actual p c A t x z Z T).growth.direct s) :
    ListHeaders.price .direct m n (coldArgs c n F z.mem q)
      (coldView (current A x) t z.mem) s.pc ≤ header p c P n (cvpBits A t).length := by
  have cap := (reservation h space e).2.2.1
  have width := header_width h mem e.floor cap
  have last : s.pc+19 ≤ P.length := (Nat.le_add_right ..).trans (placed_end e.site)
  have addr : addressBits (max (F+38) (s.pc+19)) ≤
      max (p.cap c n (cvpBits A t).length) P.length.size := by
    rcases le_total (F+38) (s.pc+19) with le | le
    · rw [max_eq_right le]
      exact (Nat.size_le_size last).trans (le_max_right ..)
    · rw [max_eq_left le]
      exact cap.trans (le_max_left ..)
  simp only [ListHeaders.price,ListHeaders.ticks,header]
  change (1 + 3 * addressBits (max (F+38) (s.pc+19)) +
    (ListHeaders.width m n (coldArgs c n F z.mem q) (coldView (current A x) t z.mem) +
      addressBits (max (F+38) (s.pc+19)) + 3)^2) * 19 ≤ _
  gcongr

#print axioms directCells
#print axioms headerWidth
#print axioms header
#print axioms price
#print axioms directCells_rate
#print axioms header_rate
#print axioms price_rate
#print axioms placed_index
#print axioms placed_end
#print axioms reservation
#print axioms header_width
#print axioms header_le

end CVPRelease.ColdConsumer
