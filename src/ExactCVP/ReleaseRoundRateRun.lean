import ExactCVP.ReleaseRoundRatePorts

/-!
# The paid handoff for the actual consumer image

The common price and address width are fixed before the input, replay,
movement list, entry state and two numerical growth allowances are chosen.
-/
namespace CVPRelease.RoundRate

open LinftySVP.Algorithm (State Program)
open CVP.Parameters (Schedule Cost HasRate Fits alpha beta gamma)
open RoundImage (Core Branches program costAll)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open FlagImage (Stage)

variable {m n pc a e : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {D H V G J : Cost}
    {P S Z : Program} {T : ℕ → ℕ} {b : Branches} {ρ δ : ℝ}

/-- The single branch contract at this entry. The bounds for the two
fees are independent of the growth allowances `a` and `e`. -/
def Bodies (P : Program) (b : Branches) (pc : ℕ) (c : Schedule)
    (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (s : State) (Z : Program)
    (T : ℕ → ℕ) (D H V : Cost) (a e : ℕ) : Prop :=
  let L := (cvpBits A t).length
  RoundImage.Calls P (reserve (seed c A t x s Z T V a e)) b pc (D n L) (H n L)

/-- All numerical estimates and the two stages on the committed action
law. Arbitrary position in the host, with a live fall-through exit. -/
theorem on_ready (full : LinearIndependent ℚ A.col) (h : TrialTable.Ready c A t x us s)
    (high : 265 ≤ (s.mem 131).toNat) (old : Stored A t x s V)
    (here : s.pc = pc) (site : Guest.Placed P pc (program b pc))
    (ha : a.size ≤ G n (cvpBits A t).length) (he : e.size ≤ J n (cvpBits A t).length)
    (calls : Bodies P b pc c A t x s Z T D H V a e) :
    let L := (cvpBits A t).length
    let B := (replay A x n).basis
    let p := tableLimits c D H V G J
    let r := seed c A t x s Z T V a e
    let q := reserve r
    let time := price c p b pc n L
    let bits := topBits c p n L
    RoundImage.Start q pc s ∧ Prices c p r b pc L (D n L) (H n L) ∧
    RoundImage.actions q = GridOrder.turns B t c us (GridSolve.search B t c Z T) ∧
    ∃ μ, Return P s r b pc (D n L) (H n L) time bits μ ∧
      Stage P s time (TrialTable.walk B t s.mem c Z T)
        (SearchFork.reached (pc+(program b pc).length) L bits (replay A x n).change) μ ∧
      Stage P s time (GridSolve.walk B t RecPlan.fair c us (GridSolve.search B t c Z T))
        (SearchFork.reached (pc+(program b pc).length) L bits (replay A x n).change) μ := by
  intro L B p r q time bits
  have entry := ready_start full h high old here Z T a e
  have paid := seed_prices (D := D) (H := H) (V := V) full h Z T b pc ha he
  obtain ⟨μ,step⟩ := RoundImage.handoff entry site h.image.out calls
  have done := return_of_stage paid h.well step
  have turns : RoundImage.actions q = GridOrder.turns B t c us (GridSolve.search B t c Z T) :=
    h.image.turns h.rows t _
  have law : RoundImage.law r = GridSolve.walk B t RecPlan.fair c us (GridSolve.search B t c Z T) := by
    rw [GridOrder.order]
    exact congrArg (fun acts => (FirstFold.seqP acts).map (CleanList.choose B t)) turns
  have input : r.inputLength = L := InputBounds.publicLength_eq A t
  have common := done.common
  rw [show (seed c A t x s Z T V a e).inputLength = L from input] at common
  refine ⟨entry, paid, turns, μ, done, common, ?_⟩
  rw [← law]
  exact common

/-- The rate statement has no host, table, growth value or endpoint in
its budgets. The data-dependent branch contracts are used only after
fixing those budgets. -/
theorem release {u v : ℝ} (fit : Fits c ρ δ) (b : Branches) (pc : ℕ)
    (hd : HasRate D u) (ld : u ≤ 1 - alpha c) (hh : HasRate H v) (lh : v ≤ 1 - gamma c)
    (hw : HasRate V 0) (hg : HasRate G 0) (hj : HasRate J 0) :
    let p := tableLimits c D H V G J
    HasRate (topBits c p) 0 ∧ HasRate (overhead c p b pc) (beta c) ∧
    HasRate (price c p b pc) (1 - alpha c) ∧
    ∀ {m n} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
      {P Z : Program} {T : ℕ → ℕ} {s : State} {a e : ℕ},
      LinearIndependent ℚ A.col → TrialTable.Ready c A t x us s →
      ScorePorts s → s.pc = pc → Guest.Placed P pc (program b pc) →
      a.size ≤ G n (cvpBits A t).length → e.size ≤ J n (cvpBits A t).length →
      Bodies P b pc c A t x s Z T D H V a e →
      let L := (cvpBits A t).length
      let r := seed c A t x s Z T V a e
      let q := reserve r
      q.top = (s.mem 212).toNat + (r.refs.xs.length*a + (n + paired r*e)) ∧
      q.top.size ≤ topBits c p n L ∧
      costAll q b pc 0 0 ≤ overhead c p b pc n L ∧
      costAll q b pc (D n L) (H n L) ≤ price c p b pc n L ∧
      ∃ μ, Return P s r b pc (D n L) (H n L) (price c p b pc n L) (topBits c p n L) μ ∧
        Stage P s (price c p b pc n L) (TrialTable.walk (replay A x n).basis t s.mem c Z T)
          (SearchFork.reached (pc+(program b pc).length) L (topBits c p n L) (replay A x n).change) μ := by
  intro p
  have rates := table_rates fit hd ld hh lh hw hg hj
  refine ⟨topBits_rate fit rates, overhead_rate fit rates b pc, price_rate fit rates b pc, ?_⟩
  intro m n A t x us P Z T s a e full h ports here site ha he calls L r q
  obtain ⟨high,old⟩ := stored_of_ports full h ports V
  obtain ⟨_,paid,_,μ,done,actual,_⟩ :=
    on_ready full h high old here site ha he calls
  exact ⟨endpoint r, paid.top, paid.control, paid.time, μ, done, actual⟩

/-- Use the already compiled table prefix with the real round program
as its consumer. The two bodies may depend on both service images. -/
abbrev Images := Schedule → Program → Program → Branches

def body (images : Images) : LargeGate.Main :=
  fun c S Z => program (images c S Z)

theorem image_length (images : Images) (c : Schedule) (S Z : Program) :
    let b := images c S Z
    let pc := TrialTable.start S
    (TrialTable.compile (body images) c S Z).length =
      pc + (103 + (b.direct (RoundImage.cold pc)).length +
        (b.paired (RoundImage.hot b pc)).length) + 174 := by
  rw [TrialTable.length, TrialTable.finish, body, RoundImage.length]

/-- The installed site follows from the compiler. No new placement or
execution premise is required for the 103 control instructions. -/
theorem installed {images : Images} (full : LinearIndependent ℚ A.col)
    (h : TrialTable.Ready c A t x us s) (ports : ScorePorts s) (here : s.pc = TrialTable.start S)
    (ha : a.size ≤ G n (cvpBits A t).length) (he : e.size ≤ J n (cvpBits A t).length)
    (calls : Bodies (TrialTable.compile (body images) c S Z) (images c S Z)
      (TrialTable.start S) c A t x s Z T D H V a e) :
    let p := tableLimits c D H V G J
    let L := (cvpBits A t).length
    ∃ μ, Stage (TrialTable.compile (body images) c S Z) s
      (price c p (images c S Z) (TrialTable.start S) n L)
      (TrialTable.walk (replay A x n).basis t s.mem c Z T)
      (SearchFork.reached (TrialTable.finish (body images) c S Z) L
        (topBits c p n L) (replay A x n).change) μ := by
  obtain ⟨high,old⟩ := stored_of_ports full h ports V
  obtain ⟨_,_,_,μ,_,run,_⟩ := on_ready full h high old here
    (TrialTable.site (body images) c S Z) ha he calls
  exact ⟨μ,run⟩

end CVPRelease.RoundRate
