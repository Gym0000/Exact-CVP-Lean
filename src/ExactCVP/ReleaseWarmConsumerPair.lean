import ExactCVP.ReleaseWarmConsumerPlaced

/-!
# Running the fixed pair up to the search boundary

The frame estimate uses just the live bank and the actual signed link left
by the outer push. The old value of register 158 is unrestricted. Both
LIST calls use the same numerical price and receive separate grants.
-/

namespace CVPRelease.WarmConsumer

open LinftySVP.Algorithm (Program State Memory addressBits bits)
open CVP.Parameters (Schedule Cost Fits HasRate labels gamma)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes)
open ReleaseImage (current hotArgs Source)
open TapeRAM (Tape unitPrice)
open TrialStock (atReg)
open TrialTable (coldPairs hotPairs)
open GridRAM (PairAt)
open HotFrames (wordBound total)
open LinkRate (const_rate scale_rate mul_zero_rate)

variable {m n J pc grant width G H d : ℕ} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {w : Tape n} {c : Schedule}
  {u q : Grid.Width} {P Z : Program} {s z y : State}
  {cap listTime : Cost} {ρ δ : ℝ} {T : ℕ → ℕ} {growth : TrialFold.Fees}

/-- The four physical blocks execute 61 + 61 + 32 + 31 instructions. -/
def frameTime (cap : Cost) : Cost := fun n L =>
  unitPrice (TrialStock.width n L + cap n L) (cap n L) * 185

def pairTime (cap listTime : Cost) : Cost := fun n L =>
  time cap listTime n L + time cap listTime n L + frameTime cap n L

theorem frame_rate (hc : HasRate cap 0) : HasRate (frameTime cap) 0 := by
  have sq := SvcRate.pow_rate (((TrialStock.width_rate.add hc).add hc).add (const_rate 3)) 2
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 hc)).add sq) (const_rate 185)

theorem pair_rate (fit : Fits c ρ δ) (hc : HasRate cap 0) (ht : HasRate listTime (1-gamma c)) :
    HasRate (pairTime cap listTime) (1-gamma c) := by
  have single := time_rate fit hc ht
  exact (single.add single).add ((frame_rate hc).raise (by linarith only [fit.gamma_bounds.2]))

theorem wordBound_le {v : Memory} (live : HotFrames.Words d v) (addr : H.size ≤ d) :
    wordBound H v ≤ d := by
  refine max_le (max_le live.link (Finset.sup_le ?_)) addr
  intro i hi
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
  exact live.bank i (List.mem_toFinset.mp mem) ne

/-- The outer push fixes the parent link at the frame base J. -/
theorem frame_bound (h : Source c A t x us z)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c)
    (start : HotPair.Begin (current A x) t (atReg z.mem 239) us (hotArgs c n us.length J u q) s)
    (link : s.mem 257 = (J : ℤ))
    (r : HotSetup.Ready true s (atReg z.mem 239) (J+38) (cvpBits (current A x) t).length
      (current A x) t w y)
    (arena : (top (J+38) m n grant).size ≤ cap n (cvpBits A t).length) :
    let L := (cvpBits A t).length
    let H := top (J+38) m n grant
    wordBound H y.mem ≤ TrialStock.width n L + cap n L := by
  intro L H
  let d := TrialStock.width n L + cap n L
  have data : TrialStock.width n L ≤ d := Nat.le_add_right ..
  have high : H.size ≤ d := arena.trans (Nat.le_add_left ..)
  have last : HotSetup.finish (J+38) m n ≤ H := by
    unfold H top HotPair.allowance
    omega
  have base : J ≤ H := by
    rw [HotSetup.finish_add] at last
    omega
  have parent : bits (s.mem 257) ≤ d := by
    rw [link, Setup.bits_nat]
    exact (Nat.size_le_size base).trans high
  have count := h.stock.port 126 (by decide)
  have rows := h.stock.port 241 (by decide)
  have cols := h.stock.port 240 (by decide)
  rw [h.stock.moves.counters.forest, Setup.bits_nat] at count
  rw [h.stock.canonical.rows, Setup.bits_nat] at rows
  rw [h.stock.canonical.rank, Setup.bits_nat] at cols
  have sc := scalar_bounds h hu hq J
  have wide : HotPair.Scalars (hotArgs c n us.length J u q) d :=
    ⟨sc.count.trans data, sc.split.trans data, sc.exponent.trans data,
      sc.num.trans data, sc.den.trans data, sc.tol.trans data, sc.div.trans data⟩
  exact wordBound_le (HotPair.frame_words start r wide parent (count.trans data)
    ((Nat.size_le_size last).trans high) (rows.trans data) (cols.trans data)) high

theorem total_le {L : ℕ} (arena : H.size ≤ cap n L)
    (words : wordBound H y.mem ≤ TrialStock.width n L + cap n L) :
    total H (wordBound H y.mem) (time cap listTime n L) (time cap listTime n L) ≤
      pairTime cap listTime n L := by
  rw [HotFrames.total_eq]
  apply Nat.add_le_add_left
  have le : addressBits H ≤ cap n L := arena
  unfold TurnStack.cost frameTime unitPrice
  gcongr

/-- One fixed tape, two consecutive calls in the caller's own program.
The returned law orders the left rows before the right rows and the
postcondition retains both tables and the shared shift. -/
theorem pair (fit : Fits c ρ δ) (h : Source c A t x us z)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c)
    (e : RoundStack.Start P (RoundStart.core c A t x z Z T width G growth)
      (HotPair.program c Z) pc J growth.trial s)
    (hot : PairAt s.mem 152 q) (margin : PairAt s.mem 154 (labels c n * u.1, u.2))
    (r : HotSetup.Ready true s (atReg z.mem 239) (J+38) (cvpBits (current A x) t).length
      (current A x) t w y)
    (arena : (top (J+38) m n grant).size ≤ cap n (cvpBits A t).length)
    (loc : pc.size ≤ cap n (cvpBits A t).length)
    (pay : Numerical P c A t x us u q w (atReg z.mem 239) (J+38) y.pc
      (digits cap n (cvpBits A t).length) grant (listTime n (cvpBits A t).length)) :
    let H := top (J+38) m n grant
    ∃ μ, FlagImage.Stage P y (pairTime cap listTime n (cvpBits A t).length)
      (HotPair.pairLaw (current A x) t w (hotArgs c n us.length J u q) us)
      (HotPair.Both y m n (J+38) H w) μ := by
  intro H
  have start := h.hotStart fit e hu hq hot margin
  have words := frame_bound h hu hq start e.snapshot.1 r arena
  have paid := budget fit h hu hq e hot margin r arena loc pay
  have put := lists_placed (y := y) e.site r.pc
  obtain ⟨μ, stage⟩ := HotPair.build (start.setup r).1 paid put
  have le := total_le (y := y) (listTime := listTime) arena words
  refine ⟨μ, stage.segment.weaken le, stage.law, ?_⟩
  intro exit mem
  obtain ⟨done, clock⟩ := stage.post exit mem
  exact ⟨done, clock.trans (Nat.add_le_add_left le _)⟩

#print axioms frameTime
#print axioms pairTime
#print axioms frame_rate
#print axioms pair_rate
#print axioms wordBound_le
#print axioms frame_bound
#print axioms total_le
#print axioms pair

end CVPRelease.WarmConsumer
