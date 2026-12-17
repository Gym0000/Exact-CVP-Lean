import ExactCVP.ReleaseImageRows

/-! # The word bound for ongoing hot calls includes the true parent link -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma hot labels table)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open GridRAM (PairAt)
open TrialStock (atReg)
open LinkRate (length_rate rank_rate const_rate)
open HotSetup (finish)
open TapeRAM (Tape)
open ListHeaders (Side)

variable {m n K F w G pc inc : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {z s v : State} {S Z : Program} {T : ℕ → ℕ}
    {p : Plan} {u q : Grid.Width} {ρ δ : ℝ}

def activeBits (p : Plan) (c : Schedule) (S Z : Program) : Cost := fun n L =>
  TrialStock.width n L + InputBounds.W L + L + n + p.cap c n L + (compile c S Z).length.size

theorem active_rate (hp : Valid p) (fit : Fits c ρ δ) (S Z : Program) :
    HasRate (activeBits p c S Z) 0 :=
  ((((TrialStock.width_rate.add InputBounds.W_rate).add length_rate).add rank_rate).add
    (hp.cap fit)).add (const_rate _)

theorem active_le (p : Plan) (c : Schedule) (S Z : Program) (n L : ℕ) :
    TrialStock.width n L + InputBounds.W L ≤ activeBits p c S Z n L ∧
    L ≤ activeBits p c S Z n L ∧ n ≤ activeBits p c S Z n L ∧
    p.cap c n L ≤ activeBits p c S Z n L ∧ (compile c S Z).length.size ≤ activeBits p c S Z n L := by
  unfold activeBits
  omega

namespace Source
variable (h : Source c A t x us z)
include h

theorem scalars (left : u ∈ TrialTable.coldPairs (current A x) c)
    (right : q ∈ TrialTable.hotPairs (current A x) c) (F : ℕ)
    (lim : TrialStock.width n (cvpBits A t).length + InputBounds.W (cvpBits A t).length ≤ w) :
    HotPair.Scalars (hotArgs c n us.length F u q) w ∧ (ForestInput.count n 4).size ≤ w := by
  have counters := h.stock.moves.counters
  have total := h.stock.port 105 (by decide)
  have split := h.stock.port 120 (by decide)
  have lbl := h.stock.port 122 (by decide)
  have exp := h.stock.port 123 (by decide)
  have reps := h.stock.port 126 (by decide)
  rw [h.stock.moves.full] at total
  rw [counters.upper] at split
  rw [counters.tags] at lbl
  rw [counters.hotTable] at exp
  rw [counters.forest] at reps
  have t1 := (Nat.le_add_right ..).trans lim
  have t2 := (Nat.le_add_left ..).trans lim
  have cold := RoundRate.filtered_width h.stock.full t x (CVP.Parameters.cold c n) left
  have warm := RoundRate.filtered_width h.stock.full t x (hot c n) right
  have actual : (labels c n*u.1).size ≤ w :=
    (TurnTable.prod_size ..).trans ((Nat.add_le_add lbl cold.1).trans lim)
  exact ⟨⟨total.trans t1,split.trans t1,exp.trans t1,warm.1.trans t2,warm.2.trans t2,
    actual,cold.2.trans t2⟩,reps.trans t1⟩

theorem live_width (e : RoundStack.Start (compile c S Z) (actual p c A t x z Z T)
    (HotPair.program c Z) pc F inc s) :
    let L := (cvpBits A t).length
    let l := activeBits p c S Z n L
    F.size ≤ l ∧ bits (s.mem 257) ≤ l ∧ (F+inc).size ≤ l := by
  intro L l
  have lim := (h.limit p Z T).trans (active_le p c S Z n L).2.2.2.1
  have upper := (Nat.size_le_size e.capacity).trans lim
  have low := (Nat.size_le_size (Nat.le_add_right F inc)).trans upper
  rw [e.snapshot.1]
  exact ⟨low,low,upper⟩

theorem bank (left : u ∈ TrialTable.coldPairs (current A x) c)
    (right : q ∈ TrialTable.hotPairs (current A x) c)
    (e : RoundStack.Start (compile c S Z) (actual p c A t x z Z T)
      (HotPair.program c Z) pc F inc s)
    (beginAt : HotPair.Begin (current A x) t (atReg z.mem 239) us (hotArgs c n us.length F u q) s)
    {b : ℕ} {tag : Tape n} (ready : HotSetup.Ready true s (atReg z.mem 239) (F+38) b
      (current A x) t tag v)
    (room : finish (F+38) m n ≤ F+inc) :
    HotFrames.Words (activeBits p c S Z n (cvpBits A t).length) v.mem := by
  obtain ⟨low,ambient,rank,_⟩ := active_le p c S Z n (cvpBits A t).length
  obtain ⟨ticket,reps⟩ := h.scalars left right F low
  obtain ⟨_,link,width⟩ := h.live_width e
  have dim := (InputBounds.input h.stock.full t).rows
  exact HotPair.frame_words beginAt ready ticket link reps ((Nat.size_le_size room).trans width)
    ((Setup.size_self m).trans (dim.trans ambient)) ((Setup.size_self n).trans rank)

end Source

#print axioms active_rate
#print axioms Source.scalars
#print axioms Source.live_width
#print axioms Source.bank
end CVPRelease.ReleaseImage
