import ExactCVP.ReleaseRoundRateHandoff

/-!
# Committing the filtered arrays, descriptor list and action law

The concrete core uses the changed basis but retains the original wire
length and change matrix. Its addresses come from the table boundary.
All numerical conclusions in this file are independent of the branch
implementations and the score data layout.
-/
namespace CVPRelease.RoundRate

open LinftySVP.Algorithm (State Program)
open CVP.Parameters (Schedule Cost HasRate Fits alpha gamma labels)
open RoundImage (Core Branches)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open InputBounds (W W_rate)
open GridSwitch (upperBase next)
open TrialTable (coldPairs hotPairs copies)
open TrialFold (Fees)

variable {m n L pc w D H : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {p : Limits} {s : State}
    {b : Branches} {Z : Program} {T : ℕ → ℕ} {g : Fees}

/-- The seed for `reserve`. No endpoint is an argument. -/
def tableCore (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (s : State) (Z : Program) (T : ℕ → ℕ) (w : ℕ) (g : Fees) : Core m n :=
  let B := (replay A x n).basis
  let X := (s.mem 131).toNat
  { B := B
    t := t
    c := c
    Z := Z
    T := T
    inputLength := InputBounds.publicLength A t
    change := (replay A x n).change
    transform := (s.mem 245).toNat
    matrix := (s.mem 167).toNat
    target := (s.mem 168).toNat
    refs := ⟨X, upperBase B c X, coldPairs B c, hotPairs B c, copies c n, labels c n⟩
    source := s.mem
    floor := (s.mem 212).toNat
    top := (s.mem 212).toNat
    width := w
    growth := g }

theorem table_input (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (s : State) (Z : Program) (T : ℕ → ℕ) (w : ℕ) (g : Fees) :
    (tableCore c A t x s Z T w g).inputLength = (cvpBits A t).length :=
  InputBounds.publicLength_eq A t

theorem accepted (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (s : State) (Z : Program) (T : ℕ → ℕ) (w : ℕ) (g : Fees) :
    Accepted (tableCore c A t x s Z T w g) (replay A x n).basis c :=
  ⟨rfl,rfl,rfl⟩

/-- Each decoded occurrence has its own fee, even if two actions agree
as distributions. The equality of action lists precedes taking a minimum. -/
theorem committed (h : TrialTable.Ready c A t x us s) (Z : Program) (T : ℕ → ℕ)
    (w : ℕ) (g : Fees) (b : Branches) (pc D H : ℕ) :
    let B := (replay A x n).basis
    let r := tableCore c A t x s Z T w g
    let q := reserve r
    let rs := TurnTable.read s.mem
    let search := GridSolve.search B t c Z T
    rs = r.script ∧
    RoundImage.actions q = rs.map (RoundImage.draw q) ∧
    RoundImage.actions q = GridOrder.turns B t c us search ∧
    (RoundImage.actions q).length = (s.mem 151).toNat ∧
    (RoundImage.actions q).length = (GridSolve.positions B (CVP.Parameters.cold c n)).length +
      1 + JoinEnvelope.repetitions B c ∧
    (RoundImage.actions q).drop (r.refs.xs.length+1) = JoinEnvelope.hotTurns B t c us Z T ∧
    RoundImage.law q = TrialTable.walk B t s.mem c Z T ∧
    RoundImage.law q = GridSolve.walk B t RecPlan.fair c us search ∧
    q.top = (s.mem 212).toNat + (rs.map (TrialFold.fee g)).sum ∧
    RoundImage.costAll q b pc D H =
      27 + ((rs.map (TrialFold.fee (RoundImage.fees q b pc D H))).sum +
        RoundImage.finishFee q b pc) := by
  intro B r q rs search
  obtain ⟨eq,act,top,time⟩ := readback r b pc D H h.image.out
  have turns : RoundImage.actions q = GridOrder.turns B t c us search :=
    h.image.turns h.rows t search
  obtain ⟨left,_,pairs⟩ := (accepted c A t x s Z T w g).positions
  refine ⟨eq, act, turns, h.image.action_count t search, ?_, ?_, rfl, ?_, top, time⟩
  · rw [act, List.length_map, eq, script_length, left, pairs]
  · rw [turns, left]
    rfl
  · rw [GridOrder.order]
    exact congrArg (fun l => (FirstFold.seqP l).map (CleanList.choose B t)) turns

/-- Per-offset provenance for the actual action being charged. -/
theorem at_offset (h : TrialTable.Ready c A t x us s) (Z : Program) (T : ℕ → ℕ)
    (w : ℕ) (g : Fees) {k : ℕ} (hk : k < (s.mem 151).toNat) :
    let r := reserve (tableCore c A t x s Z T w g)
    let item := TrialTable.slot s.mem k
    TrialTable.Valid s.mem k item ∧
    (TurnTable.read s.mem)[k]? = some item ∧
    (RoundImage.actions r)[k]? = some (RoundImage.draw r item) := by
  intro r item
  have read : (TurnTable.read s.mem)[k]? = some item := by
    simp only [TurnTable.read, List.getElem?_map, List.getElem?_range hk, Option.map_some]
    rfl
  refine ⟨h.image.valid hk, read, ?_⟩
  change ((TurnTable.read s.mem).map (RoundImage.draw r))[k]? = _
  rw [List.getElem?_map, read]
  rfl

/-- Use the public pointer bound supplied by the table writer. -/
theorem table_prices (full : LinearIndependent ℚ A.col) (h : TrialTable.Ready c A t x us s)
    (Z : Program) (T : ℕ → ℕ) (b : Branches) (pc : ℕ)
    (ptr : TrialTable.pointers c n (cvpBits A t).length ≤ p.floorBits n (cvpBits A t).length)
    (width : w ≤ p.width n (cvpBits A t).length)
    (direct : g.direct.size ≤ p.directBits n (cvpBits A t).length)
    (trial : g.trial.size ≤ p.trialBits n (cvpBits A t).length)
    (fallback : g.fallback.size ≤ p.fallbackBits n (cvpBits A t).length)
    (hd : D ≤ p.direct n (cvpBits A t).length) (hh : H ≤ p.trial n (cvpBits A t).length) :
    Prices c p (tableCore c A t x s Z T w g) b pc (cvpBits A t).length D H :=
  prices ((accepted c A t x s Z T w g).replay_counts full t)
    ⟨width, h.bound.trans ptr, direct, trial, fallback⟩ b pc hd hh

/-- The table writer's pointer bound in executable arithmetic. The
only variable power in the movement count is evaluated with Nat.pow. -/
def initialBits (c : Schedule) : Cost := fun n L =>
  let wire := 8 * Nat.pow (W L + W L + 1) 2
  let inc := W L + n + n*n + L + (2 + 2*(L*n)) + 2 + wire + 2*(wire * wire)
  let extra := W L * Nat.pow 2 (132 * CVP.Parameters.hot c n) * inc
  let cap := MoveLimits.addr n L + ShortBits.width extra + 1 + MoveLimits.digits n L
  let limit := cap + L + 2*n + 5
  5 * (limit + 4*FilterWidths.count n L + 66) + n + 9 + 8

theorem initialBits_eq (c : Schedule) : initialBits c = TrialTable.pointers c := by
  funext n L
  simp only [initialBits, ShortBits.width_eq]
  rfl

/-- A convenient choice for a table consumer. The caller's width can
be any rate-zero bound needed by the signed rows returned by the bodies
and by the saved scale word. The other signed fields are covered here. -/
def tableLimits (c : Schedule) (D H V G J : Cost) : Limits where
  direct := D
  trial := H
  width := fun n L => max (V n L) (2 * W L + n)
  floorBits := initialBits c
  directBits := G
  trialBits := J
  fallbackBits := fun n _ => ShortBits.width n

theorem table_rates {ρ δ u v : ℝ} {D H V G J : Cost}
    (fit : Fits c ρ δ) (hd : HasRate D u) (ld : u ≤ 1 - alpha c)
    (hh : HasRate H v) (lh : v ≤ 1 - gamma c)
    (hw : HasRate V 0) (hg : HasRate G 0) (hj : HasRate J 0) :
    Rates c (tableLimits c D H V G J) :=
  Rates.of_le hd ld hh lh
    (FinishRate.max_rate hw ((LinkRate.scale_rate 2 W_rate).add LinkRate.rank_rate))
    (show HasRate (initialBits c) 0 from (initialBits_eq c).symm ▸ TrialTable.pointers_rate fit)
    hg hj (width_rate LinkRate.rank_rate)

/-- Reserve exactly n cells for the zero vector. The body allowances may
vary across entries with the same public rank and wire length. -/
def allocation (n a e : ℕ) : Fees := ⟨a,e,n,0⟩

def seed (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (s : State) (Z : Program) (T : ℕ → ℕ) (V : Cost) (a e : ℕ) : Core m n :=
  let L := InputBounds.publicLength A t
  tableCore c A t x s Z T (max (V n L) (2 * W L + n)) (allocation n a e)

theorem seed_width (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (s : State) (Z : Program) (T : ℕ → ℕ) (V : Cost) (a e : ℕ) :
    let L := (cvpBits A t).length
    (seed c A t x s Z T V a e).width = max (V n L) (2 * W L + n) := by
  simp only [seed, InputBounds.publicLength_eq, tableCore]

theorem seed_prices {D H V G J : Cost} {a e : ℕ}
    (full : LinearIndependent ℚ A.col) (h : TrialTable.Ready c A t x us s)
    (Z : Program) (T : ℕ → ℕ) (b : Branches) (pc : ℕ)
    (ha : a.size ≤ G n (cvpBits A t).length) (he : e.size ≤ J n (cvpBits A t).length) :
    let L := (cvpBits A t).length
    Prices c (tableLimits c D H V G J) (seed c A t x s Z T V a e) b pc L (D n L) (H n L) := by
  intro L
  have ptr : TrialTable.pointers c n L ≤ initialBits c n L := by rw [initialBits_eq]
  exact table_prices full h Z T b pc ptr (seed_width c A t x s Z T V a e).le
    ha he (ShortBits.width_eq n).symm.le le_rfl le_rfl

end CVPRelease.RoundRate
