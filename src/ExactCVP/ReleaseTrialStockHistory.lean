import ExactCVP.ReleaseTrialStockChronology

/-! # Public all-history certificates for the trial consumer -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

open LinftySVP.Algorithm (bits)
open GridArgs (hotRows coldRows)
open TurnTable (read)
variable {S : Program} {U : Cost}

/-- All requested widths, read from the same memory. The old end F is a
parameter so advancing 212 does not invalidate this certificate. -/
structure Widths (m n F w : ℕ) (v : Memory) : Prop where
  frontier : F.size ≤ w
  port : ∀ i, Live i → bits (v i) ≤ w
  cols : Block v (atReg v 244) (n*m+m) w
  change : Block v (atReg v 245) (n*n) w
  wire : Block v (atReg v 239) (Input.fieldCount m n) w
  matrix : Block v (atReg v 221) (m*n) w
  target : Block v (atReg v 222) m w
  zeros : Block v (atReg v 223) m w
  lower : ∀ i < atReg v 132, Pair v (atReg v 131+2*i) (atReg v 150) w
  upper : ∀ j < atReg v 115, Pair v (atReg v 119+2*j) (atReg v 150) w
  tables : ∀ p, atReg v 131 ≤ p → p < F → bits (v p) ≤ w

theorem Stock.widths (h : Stock c A t x us F v) :
    Widths m n F (width n (cvpBits A t).length) v :=
  ⟨h.frontier,h.port,h.columns,h.transform,h.fields,h.scores.1,h.scores.2.1,h.scores.2.2,
    h.pairs.1,h.pairs.2,h.array_words⟩

/-- The two row tables have exactly the physical lengths, without a
second copy at the shorter length. -/
theorem Stock.rows (h : Stock c A t x us F v) :
    let B := (replay A x n).basis
    let short := ForestInput.prefixOf B (cold c n) 4 us
    v 105 = (us.length:ℤ) ∧ v 127 = (short.length:ℤ) ∧
    us.take (atReg v 127) = short ∧
    hotRows n v = us ∧ coldRows n v = short ∧
    TableAt v (atReg v 224) us.get ∧ TableAt v (atReg v 224) short.get := by
  intro B short
  obtain ⟨whole,part,_,data,_⟩ := h.moves.both
  have sm := h.moves.samples
  have len : short.length = atReg v 127 := (congrArg List.length part.symm).trans sm.shortLength
  refine ⟨h.moves.full,by rw [len]; exact signed h.moves.counters.shorter,
    sm.take.trans part,whole,part,h.moves.rows,?_⟩
  rw [part] at data
  exact data

/-- Complete reusable stock on one supported path. No condition is
placed on guest success, nearest-point events or the selection of a winner. -/
structure History (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (S : Program) (U : Cost) (F : ℕ) (v : Memory) : Prop where
  stock : Stock c A t x us F v
  path : x ∈ (Greedy.history A (Driver.rounds n) S U n).support
  sample : Sampled (replay A x n).basis c S U us
  greedy : InputBounds.History A S U x (cvpBits A t).length
  inputs : InputBounds.BeforeTables A t (replay A x n) (cvpBits A t).length n
  layout : Layout m n F v
  widths : Widths m n F (width n (cvpBits A t).length) v
  fullRows : Block v (atReg v 224) (atReg v 105*n) (width n (cvpBits A t).length)
  coldRows : Block v (atReg v 224) (atReg v 127*n) (width n (cvpBits A t).length)
  table : NextTurn.Table v (atReg v 131) (coldPairs (replay A x n).basis c)
    (atReg v 119) (hotPairs (replay A x n).basis c) (atReg v 125) (atReg v 150) (read v)
  stop : atReg v 150 + 3*(read v).length = F
  order : ∀ search, TrialTable.actions (replay A x n).basis t v search =
    GridOrder.turns (replay A x n).basis t c us search

theorem Stock.supported (h : Stock c A t x us F v)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hu : Sampled (replay A x n).basis c S U us) : History c A t x us S U F v := by
  obtain ⟨_,all,part⟩ := h.samples hu
  obtain ⟨tab,_,stop⟩ := h.tables.physical
  exact ⟨h,hx,hu,InputBounds.history_bounds h.full t hx,h.inputs,h.layout,h.widths,
    all,part,tab,stop,h.actions⟩

theorem History.keep (h : History c A t x us S U F u) (fr : Frame F u v) :
    History c A t x us S U F v := (h.stock.keep fr).supported h.path h.sample

/-- The allocating caller need only prove preservation of the live
ports and the occupied high prefix. The new free tail belongs to the caller. -/
theorem History.allocate (h : History c A t x us S U F u)
    (low : ∀ i, Live i → v i = u i) (high : ∀ i, 265 ≤ i → i < F → v i = u i)
    {G : ℕ} (ge : F ≤ G) (ptr : v 212 = (G:ℤ)) (clean : Guest.Clean G v) :
    History c A t x us S U F v ∧ NextTurn.Ports v G n (labels c n) ∧
      atReg v 150 + 3*(read v).length ≤ G ∧
      ∀ Z T, TrialTable.walk (replay A x n).basis t v c Z T =
        TrialTable.walk (replay A x n).basis t u c Z T := by
  have fr : Frame F u v := ⟨low,high⟩
  have out := h.keep fr
  exact ⟨out,out.stock.ports ge ptr clean,out.stop.le.trans ge,h.stock.law fr⟩

#print axioms Stock.widths
#print axioms Stock.rows
#print axioms Stock.supported
#print axioms History.keep
#print axioms History.allocate

end CVPRelease.TrialStock
