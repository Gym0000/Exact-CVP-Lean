import ExactCVP.ReleaseColdConsumerInvoice
import ExactCVP.ReleaseColdConsumerHeader
import ExactCVP.ReleaseOriginalCast
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseRootDigits
import ExactCVP.ReleaseInputBounds

/-!
# Numerical inputs of one cold request

The descriptor uses the literal integer pair from the filtered grid.
Only the four data pointers and the two Gram pointers vary with placement.
The request contains the short movement list, with its original row order.
-/
namespace CVPRelease.ColdConsumer

open LinftySVP.Algorithm (Memory Program State bits)
open CVP.Parameters (Schedule Cost cold labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open ReleaseImage (Plan Source current actual)
open InputBounds (W)
open ForestInput (prefixOf)
open RootReturn (Data)

variable {m n w H g a pc fields matrix target moves : ℕ} {c : Schedule} {p : Plan}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {q : Grid.Width} {D : Data m n} {S P : Program} {U : Cost}

/-- Only the incoming data addresses are parameters of the descriptor.
The matrix and target slots refer to the cleared score data. -/
def request (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (q : Grid.Width) (fields matrix target moves : ℕ) : Data m n :=
  let B := (replay A x n).basis
  { A := B, t := t, us := prefixOf B (cold c n) 4 us
    fields := fields, matrix := matrix, target := target, moves := moves
    d := cold c n, a := n-labels c n, x := q.1, y := q.2, b := 0, q := 1 }

/-- Pure facts about the input, independent of the worker state, the
program, the observation clocks and the location of any output. -/
structure Live (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (q : Grid.Width) (w : ℕ) : Prop where
  regime : Regime.Valid c n
  accepted : FlagBound.Accepted A (Greedy.changes A x)
  inputs : InputBounds.BeforeTables A t (replay A x n) (cvpBits A t).length n
  pair : q ∈ TrialTable.coldPairs (current A x) c
  count : us.length = GridArgs.hotCount (current A x) c
  rows : FinishRate.rowWidth (prefixOf (current A x) (cold c n) 4 us) ≤ W (cvpBits A t).length
  grid : TrialStock.PairBits w q
  scale : (Twice.inputDen (current A x) t).size ≤ w
  scoreX : Edge.FitsTable w (ScoreRAM.clearedX (current A x) t)
  scoreV : Edge.Fits w (ScoreRAM.clearedV (current A x) t)

/-- No disjointness, memory contents or later addresses are required.
In particular the parameters g and a are the column and cache pointers. -/
structure Incoming (D : Data m n) (H g a pc : ℕ) (P : Program) (cap : ℕ) : Prop where
  fields : D.fields ≤ H
  matrix : D.matrix ≤ H
  target : D.target ≤ H
  moves : D.moves ≤ H
  columns : g ≤ H
  cache : a ≤ H
  cursor : H.size ≤ cap
  code : pc ≤ P.length

/-- The single remaining estimate. The allocation starts after the push,
and the time starts after the header. All sizes use the original wire. -/
def PerList (p : Plan) (c : Schedule) (P : Program) (grant time : Cost) : Prop :=
  ∀ {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (us : List (Coeff n))
    (q : Grid.Width),
    let L := (cvpBits A t).length
    Live c A t x us q (p.width n L) →
    ∀ H fields matrix target moves g a pc,
      let D := request c A t x us q fields matrix target moves
      Incoming D H g a pc P (p.cap c n L) →
      Invoice D H g a pc P (H+grant n L) (p.width n L) (time n L)

theorem Incoming.bits {cap : ℕ} (h : Incoming D H g a pc P cap) :
    D.fields.size ≤ cap ∧ D.matrix.size ≤ cap ∧ D.target.size ≤ cap ∧
    D.moves.size ≤ cap ∧ g.size ≤ cap ∧ a.size ≤ cap ∧ pc.size ≤ P.length.size :=
  let small := fun {i : ℕ} (le : i ≤ H) => (Nat.size_le_size le).trans h.cursor
  ⟨small h.fields,small h.matrix,small h.target,small h.moves,small h.columns,
    small h.cache,Nat.size_le_size h.code⟩

theorem live_of_history {v : Memory} {f : ℕ}
    (data : TrialStock.History c A t x us S U f v)
    (mem : q ∈ TrialTable.coldPairs (current A x) c)
    (grid : TrialStock.PairBits w q) (scale : bits (v 220) ≤ w)
    (hx : Edge.FitsTable w (ScoreRAM.clearedX (current A x) t))
    (hv : Edge.Fits w (ScoreRAM.clearedV (current A x) t)) :
    Live c A t x us q w := by
  rw [data.stock.canonical.scale] at scale
  have rows := FinishRate.transmitted (S := S) (U := U) (sch := c)
    data.inputs.movement data.sample (cold c n)
  exact ⟨Regime.runs_iff.mp data.stock.main,data.greedy.accepted,data.inputs,mem,
    data.stock.moves.length,rows.2,grid,scale,hx,hv⟩

theorem live_of_base {r : RoundImage.Core m n} {f : ℕ}
    (data : TrialStock.History c A t x us S U f r.source)
    (mem : q ∈ TrialTable.coldPairs (current A x) c) (base : RoundImage.Base r)
    (basis : r.B = current A x) (tgt : r.t = t)
    (array : r.refs.xs = TrialTable.coldPairs (current A x) c) :
    Live c A t x us q r.width := by
  have grid := base.sizes q (List.mem_append.mpr (.inl (array.symm ▸ mem)))
  have mx := base.source.hx
  have tg := base.source.hv
  rw [basis,tgt] at mx tg
  exact live_of_history data mem grid base.scale mx tg

/-- Recover the numerical inputs from any supported path and the caller's
existing score data. No successful guest response is used. -/
theorem live_of_source {z : State} {Z : Program} {T : ℕ → ℕ}
    (h : Source c A t x us z)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hu : TrialStock.Sampled (replay A x n).basis c S U us)
    (mem : q ∈ TrialTable.coldPairs (current A x) c)
    (base : RoundImage.Base (actual p c A t x z Z T)) :
    Live c A t x us q (p.width n (cvpBits A t).length) := by
  exact live_of_base (h.stock.supported hx hu) mem base rfl rfl rfl

namespace Live
variable (h : Live c A t x us q w)
include h

theorem full : LinearIndependent ℚ A.col := h.inputs.original.independent

theorem independent : LinearIndependent ℚ (current A x).col :=
  h.inputs.state.stage.represents.independent

theorem rank : 0 < n := lt_of_lt_of_le (by decide) h.regime.rank

/-- The numerator and denominator belong to the accepted array before
decoding. Hence an equivalent rational with larger words cannot be substituted. -/
theorem position : GridSolve.decode q ∈ GridSolve.positions (current A x) (cold c n) :=
  FuelRate.position h.pair

theorem pair_bounds :
    0 < q.1 ∧ 0 < q.2 ∧ q.1.size ≤ W (cvpBits A t).length ∧ q.2.size ≤ W (cvpBits A t).length :=
  let v := FuelRate.actual_pair h.inputs (List.mem_filter.mp h.pair).1
  ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1⟩

theorem split : 15 * cold c n ≤ n := by
  have le := (SpineBudget.filter_cut (List.mem_filter.mp h.position).2).2.1
  omega

theorem movement :
    let B := current A x
    let xs := prefixOf B (cold c n) 4 us
    xs.length = GridArgs.coldCount B c ∧ 0 < xs.length ∧ xs.length ≤ us.length ∧
      xs.length ≤ W (cvpBits A t).length * 2^(132*cold c n) ∧
      RootDigits.Rows (W (cvpBits A t).length) xs := by
  intro B xs
  obtain ⟨pos,le⟩ := GridArgs.prefix_bound B c
  have enough : GridArgs.coldCount B c ≤ us.length := le.trans_eq h.count.symm
  have len : xs.length = GridArgs.coldCount B c := List.length_take_of_le enough
  exact ⟨len,pos.trans_eq len.symm,len.le.trans enough,
    len.le.trans (h.inputs.movement.repetitions _),RootDigits.rows_iff.mpr h.rows⟩

/-- Arithmetic and count bounds on all supported backward histories for
the exact scale accepted by the physical array filter. -/
theorem original :
    let B := current A x
    let Q := GridSolve.decode q
    SpineBudget.Original B t Q RationalChart.Exact.zero (cold c n) (n-labels c n)
      (cvpBits A t).length (SpineBudget.backwards B Q) :=
  (SpineBudget.replay_filtered h.full t x h.position (n-labels c n)).1

/-- The score can be computed at the original width even when no previous
candidate or movement row is retained by the list. -/
theorem score {v : Coeff n} (hv : Edge.Fits w v) :
    bits (CVPBase.Distance.key (current A x) t v) ≤ ScoreRAM.scoreWidth w m n :=
  ScoreRAM.score_bits h.scoreX h.scoreV hv

end Live

#print axioms request
#print axioms Live
#print axioms Incoming
#print axioms PerList
#print axioms Incoming.bits
#print axioms live_of_history
#print axioms live_of_base
#print axioms live_of_source
#print axioms Live.full
#print axioms Live.independent
#print axioms Live.rank
#print axioms Live.position
#print axioms Live.pair_bounds
#print axioms Live.split
#print axioms Live.movement
#print axioms Live.original
#print axioms Live.score

end CVPRelease.ColdConsumer
