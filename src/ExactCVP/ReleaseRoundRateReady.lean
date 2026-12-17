import ExactCVP.ReleaseRoundRateTable

/-!
# Building the round precondition at the committed table

The physical hypotheses below describe the cleared score data, change
matrix and saved scale. Table addresses, positive fractions, their widths,
the label counter and the exact reservation follow from earlier contracts.
-/
namespace CVPRelease.RoundRate

open LinftySVP.Algorithm (State Program bits)
open CVP.Parameters (Schedule Cost cold hot labels)
open RoundImage (Core Branches)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open InputBounds (W)
open GridSwitch (upperBase next)
open TrialTable (coldPairs hotPairs)

variable {m n pc a e w : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {V : Cost}
    {Z : Program} {T : ℕ → ℕ}

/-- The movement rows force both accepted arrays above the guest header
at every positive rank, even when both arrays are empty. -/
theorem arrays_high (h : TrialTable.Ready c A t x us s) (pos : 0 < n) :
    265 ≤ (s.mem 131).toNat := by
  obtain ⟨o,lo,hi,len,_⟩ := h.rows
  have count : 12 ≤ us.length := by
    rw [len, GridArgs.hotCount, Moves.repetitions_eq]
    have pow (d : ℕ) : 2 ≤ 2^(132*d+1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 132*d+1)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Weak.tax_pos _) (pow _)) (by omega : 6 ≤ _)
  have cells := count.trans (Nat.le_mul_of_pos_right us.length pos)
  omega

/-- Bound the actual stored numerator and denominator without replacing
the fraction by its normalized value. -/
theorem filtered_width (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (x : Tapes n) (d : ℕ) {u : Grid.Width}
    (hu : u ∈ GridSwitch.listAt (replay A x n).basis d) :
    u.1.size ≤ W (cvpBits A t).length ∧ u.2.size ≤ W (cvpBits A t).length := by
  have orig := InputBounds.input full t
  have raw : u ∈ Grid.squares (Grid.matrixGrid (replay A x n).basis) :=
    (List.mem_filter.mp hu).1
  obtain ⟨num,den⟩ := InputBounds.square_fields orig.rows orig.cols (orig.state x n).wire raw
  have bound := InputBounds.power_le_W (cvpBits A t).length
    (show 9 ≤ 41 by decide) (show 142 ≤ 2^40 by decide)
  exact ⟨num.trans bound, den.trans bound⟩

/-- Only the resident score fields are required here. The signed bounds
for the two cleared arrays are supplied by the original wire estimate. -/
structure ScoreData (B : Basis m n) (t : Fin m → ℚ) (s : State) : Prop where
  xHigh : 265 ≤ (s.mem 167).toNat
  vHigh : 265 ≤ (s.mem 168).toNat
  xEnd : (s.mem 167).toNat + m*n ≤ (s.mem 212).toNat
  vEnd : (s.mem 168).toNat + m ≤ (s.mem 212).toNat
  rows : s.mem 165 = (m:ℤ)
  cols : s.mem 166 = (n:ℤ)
  xs : Edge.TableAt s.mem (s.mem 167).toNat (ScoreRAM.clearedX B t)
  vs : Edge.RowAt s.mem (s.mem 168).toNat (ScoreRAM.clearedV B t)

theorem ScoreData.data (h : ScoreData (replay A x n).basis t s)
    (full : LinearIndependent ℚ A.col) (hw : 2 * W (cvpBits A t).length ≤ w) :
    TurnWinner.Data (s.mem 212).toNat w (s.mem 167).toNat (s.mem 168).toNat
      (replay A x n).basis t s.mem := by
  have orig := InputBounds.input full t
  have wire := (orig.targets (orig.state x n)).direct.length
  have fit : ScoreRAM.wireWidth (replay A x n).basis t 0 ≤ w := by
    rw [ScoreRAM.wireWidth, max_eq_left (Nat.zero_le _)]
    exact (Nat.mul_le_mul_left 2 wire).trans hw
  obtain ⟨hx,hv⟩ := ScoreRAM.cleared_bits (replay A x n).basis t 0
  have port (i : ℕ) (hi : 265 ≤ (s.mem i).toNat) : s.mem i = ((s.mem i).toNat : ℤ) := by
    omega
  exact ⟨h.xHigh, h.vHigh, h.xEnd, h.vEnd, h.rows, h.cols, port _ h.xHigh, port _ h.vHigh,
    h.xs, h.vs, fun i j => (hx i j).trans fit, fun i => (hv i).trans fit⟩

/-- External data that the table writer alone does not certify. -/
structure Stored (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (s : State) (V : Cost) : Prop where
  score : ScoreData (replay A x n).basis t s
  change : TurnWinner.ChangeAt (cvpBits A t).length (s.mem 212).toNat (s.mem 245).toNat
    (replay A x n).change s.mem
  transform : 265 ≤ (s.mem 245).toNat
  scale : bits (s.mem 220) ≤ max (V n (cvpBits A t).length) (2 * W (cvpBits A t).length + n)

theorem table_layout (h : TrialTable.Ready c A t x us s) :
    let B := (replay A x n).basis
    let X := (s.mem 131).toNat
    let Y := upperBase B c X
    X ≤ Y ∧ Y ≤ next B c X ∧ next B c X ≤ (s.mem 212).toNat ∧
    s.mem 212 = ((s.mem 212).toNat : ℤ) := by
  intro B X Y
  obtain ⟨l,u⟩ := TrialTable.layout B c X
  have left : X ≤ Y := (Nat.le_add_right ..).trans_eq l
  have right : Y ≤ next B c X := (Nat.le_add_right ..).trans_eq u
  refine ⟨left, right, ?_⟩
  rw [h.image.out.next, Int.toNat_natCast]
  exact ⟨Nat.le_add_right .., rfl⟩

theorem seed_base (full : LinearIndependent ℚ A.col) (h : TrialTable.Ready c A t x us s)
    (high : 265 ≤ (s.mem 131).toNat) (old : Stored A t x s V)
    (Z : Program) (T : ℕ → ℕ) (a e : ℕ) :
    RoundImage.Base (seed c A t x s Z T V a e) := by
  let r := seed c A t x s Z T V a e
  let B := (replay A x n).basis
  let X := (s.mem 131).toNat
  let L := (cvpBits A t).length
  have width : r.width = max (V n L) (2*W L + n) := seed_width ..
  have low : 2*W L + n ≤ r.width := (le_max_right ..).trans_eq width.symm
  have wire : 2*W L ≤ r.width := (Nat.le_add_right ..).trans low
  obtain ⟨xy,yd,df,_⟩ := table_layout h
  have hi := high.trans xy
  obtain ⟨left,right⟩ := TrialTable.layout B c X
  have l := NextTurn.rows_of_pack h.image.arrays.coldWords (fun _ => by omega)
    (NextTurn.accepted_positive B (cold c n))
  have u := NextTurn.rows_of_pack h.image.arrays.hotWords (fun _ => by omega)
    (NextTurn.accepted_positive B (hot c n))
  have change : TurnWinner.ChangeAt r.inputLength r.floor r.transform r.change r.source := by
    change TurnWinner.ChangeAt (InputBounds.publicLength A t) _ _ _ _
    rw [InputBounds.publicLength_eq]
    exact old.change
  refine ⟨old.score.data full wire, change, old.transform, high, hi,
    left.le.trans (yd.trans df), right.le.trans df, l, u, h.rows.registers.1.counters.tags,
    ?_, old.scale.trans_eq width.symm, ?_, le_rfl⟩
  · exact (FinishRate.size_self (labels c n)).trans
      ((InputBounds.labels_le c n).trans ((Nat.le_add_left ..).trans low))
  · intro q hq
    have fields : q.1.size ≤ W L ∧ q.2.size ≤ W L := by
      rcases List.mem_append.mp hq with leftMem | rightMem
      · exact filtered_width full t x (cold c n) leftMem
      · exact filtered_width full t x (hot c n) rightMem
    have le : W L ≤ r.width := by omega
    exact ⟨fields.1.trans le, fields.2.trans le⟩

/-- The room proof is an equality. Entry cleanliness comes from Ready. -/
theorem ready_start (full : LinearIndependent ℚ A.col) (h : TrialTable.Ready c A t x us s)
    (high : 265 ≤ (s.mem 131).toNat) (old : Stored A t x s V) (here : s.pc = pc)
    (Z : Program) (T : ℕ → ℕ) (a e : ℕ) :
    RoundImage.Start (reserve (seed c A t x s Z T V a e)) pc s := by
  obtain ⟨xy,yd,_,free⟩ := table_layout h
  exact start (seed_base full h high old Z T a e) here h.live h.well rfl h.image.out
    (high.trans (xy.trans yd)) free h.clean

end CVPRelease.RoundRate
