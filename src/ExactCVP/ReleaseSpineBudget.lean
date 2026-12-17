import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseForestCost
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseFilterWidths
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseRecursiveWidth
import ExactCVP.ReleaseSpineBudgetProofs

/-!
# Original-input ledger for the reversed projection chain

* `release` takes arbitrary greedy tapes and only the positive variance
  and the executable cut test. The count theorem even works for any
  other target on the same basis. `all_histories` omits preprocessing.
* `output` and `Priced.readback` specialize to the actual RAM record order.
  `next`, `cursor_step` and `prefix_transport` expose the shared child at
  each step. `Payment.report` links the typed forest inventory on the
  same tape, with the same log of requests.
* `replay_filtered` additionally gives arithmetic widths from the public
  wire. `Original.finite` and `Original.support_range` give deterministic
  replay and exact support of the joint history and original roots.
* `uniform` charges one direct call or one of the two shifted calls with
  arbitrary rate-zero work per item. `scheduled` includes the actual
  ForestLoop price, shared row scans and random tape on the finite grid.
  Aggregate costs of the surrounding driver are separate.
* `Measured`, `measured_direct`, `measured_hot` allow a later implementation
  to choose a different supported path at every size. `Site.Fits` states
  the local word and per-tree hypotheses needed only for loop prices.

For b = 6 + logarithm n, w = pad n and r = n - 16*d, write
R(l) = 16 * 2^(l+5*w) * (l+w+b+1). The auxiliary record cap is
2*R(r) - 2*R(0). At most three times this many items pay the auxiliary
controllers. One more copy of the record cap plus one pays for all the
shared tables, including the terminal singleton. The original controller
adds exactly (2^(n-d+4*w) + 2^(a+19*d+4*w) + 1) * 32*(n+6).

The filter proof uses `SpineLaw.initial_step` and `Spine.Trace.descent`.
The sum uses `ForestCost.rows_double`. For coefficient magnitudes use
`InputBounds.Input.state`, `InputBounds.Input.beforeTables` and
`LevelBits.level_bounds` on the actual selected suffix. The signed width
adds one polynomial per level. `RecursiveWidth.length_bits` is used only
for the length entering a sampler. No reduction or rank-regime premise
enters these estimates.

Check in dependency order with stem ReleaseSpineBudget and suffixes
Cut, Counts, Tables, Prefix, Request, Rate, Reader, Tape, Original,
Controller, Cursor, Public, Replay, Capture, Support, Report, Transfer,
Boundary, Unreduced, Uniform, Programs, Proofs, then this entry.
-/

namespace CVPRelease.SpineBudget

open Spec (Basis cvpBits)
open Greedy (Tapes)
open Spine (Frame)
open SpineLaw (Agreement confidence edges joint History rank)
open RecPlan (fair)
open ForestCost (total treeCap indexCap)
open ActualTags (queries tolerance)
open CVP.Parameters (Cost HasRate Schedule Fits cold hot labels table alpha gamma)
open CVPBase (gsLengthSq)

variable {p n d a L : ℕ} {A B : Basis p n} {t : Fin p → ℚ} {q margin : ℚ}
    {back : List (Frame n)} {c : Schedule} {ρ δ : ℝ} {F T U : Cost}

/-- Public numerical ledger before any success test. In particular the
first zero cut is allowed, and the charge includes all failed forests.
Here q is the positive squared width actually given to the filter. -/
theorem release (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (pos : 0 < q) (ok : GridSolve.allowed (basis B x) d q = true) (a : ℕ) :
    let A := basis B x
    let L := (cvpBits B t).length
    let back := backwards A q
    let b := 6 + Regime.logarithm n
    let r := n - 16*d
    let es := edges back
    LinearIndependent ℚ A.col ∧ p ≤ L ∧ n ≤ L ∧
    16*d ≤ (Projector.step A q n).cut.val ∧ rank A q ≤ r ∧
    es.length ≤ r ∧ es.length + 1 = back.length ∧
    (∀ e ∈ es, let g := e.2
      g.cols = e.1.remaining ∧ 0 < g.cols ∧ g.remaining < g.cols ∧
      g.cols ≤ rank A q ∧ g.cols ≤ r ∧ 16*d ≤ g.start ∧
      ∀ addr, let z := ForestArgs.emitArgs n g.cols g.result.index addr
        z.Valid ∧ z.arrivals ≤ treeCap n r ∧ z.cap ≤ treeCap n r ∧
        z.reps ≤ Cover.repetitions r (Regime.pad n) b ∧ z.slots ≤ rowLimit n d) ∧
    (∀ base, let args := emitted base
      Counts n d back base ∧
      total (fun e => (args e).arrivals * (args e).reps) es ≤ recordLimit n d ∧
      total (fun e => (args e).cap * (args e).reps) es ≤ recordLimit n d ∧
      total (fun e => ((args e).arrivals + (args e).cap + 1) * (args e).reps) es ≤
        recordLimit n d * 3) ∧
    (∀ y : Fin p → ℚ, ∀ h ∈ (joint fair A y b back).support,
      HistoryBounds A y q b d back h ∧
      scans h ≤ recordLimit n d + 1 ∧ words h ≤ (recordLimit n d + 1)*n ∧
      (∀ base addr, measure base back (original A q d a addr) h ≤ budget n d a) ∧
      ∀ i (hi : i < back.length),
        let child := SpineLaw.top (h.drop (back.length-(i+1)))
        Child A y b back[i] child ∧ child.length ≤ rowLimit n d ∧
        child.length.size ≤ indexCap n b r ∧ child.flatten.length ≤ rowLimit n d * r) ∧
    Payment A t q d a back ∧
    ∀ w : Fin n → Bool, Payment A (queries A t w).1 q d a back ∧
      Payment A (queries A t w).2 q d a back := by
  intro A L back b r es
  obtain ⟨ind,_,_,cut,saved,any,orig,warm⟩ := replay full t x pos ok a
  have src := InputBounds.input full t
  refine ⟨ind,src.rows,src.cols,cut,saved,orig.count.2.trans saved,orig.count.1,
    ?_,?_,?_,orig,warm⟩
  · rintro ⟨f,g⟩ he
    obtain ⟨link,_,_,lo,drop,le,limit,start⟩ := edge_rank orig.law ok he
    refine ⟨link.cols,lo,drop,le,limit,start,fun addr => ?_⟩
    have e := emission orig.law ok he addr
    exact ⟨e.valid,e.arrival_le,e.cap_le,e.reps_le,e.slots_le⟩
  · intro base args
    have h := orig.auxiliary base
    exact ⟨h,h.weighted.2.1,h.weighted.2.2.1,h.volume⟩
  · intro y h mem
    obtain ⟨hist,paid⟩ := (any y).histories h mem
    refine ⟨hist,hist.rows,hist.payload.trans (Nat.mul_le_mul_right _ hist.rows),paid,?_⟩
    intro i hi child
    have part := (prefix_iff hi).mpr ⟨h,mem,rfl⟩
    obtain ⟨_,cur,_,len,cnt,words,_⟩ := prefix_bounds (any y).law ok hi part
    exact ⟨cur,len,cnt,words⟩

/-- Transfer the whole numerical and arithmetic contract to a returned
record bank. The only seed requirement is its represented value. -/
theorem Priced.readback {u r price : ℕ} {mem : LinftySVP.Algorithm.Memory}
    {C : LevelReuse.Cache n} {seed : PickScan.Fraction}
    (cert : Priced A t q margin d a L back F T price)
    (out : SpineRAM.Output u r (gsLengthSq A) q C seed mem)
    (val : (seed.num : ℚ) / seed.den = q) :
    Priced A t q margin d a L (SpineRAM.readBackwards n mem) F T price := by
  have law := SpineLaw.output out cert.positive val t (confidence n)
  rw [law.records,← cert.law.records]
  exact cert

/-- Uniform rates for arbitrary per-item overhead. Payment is over the
actual history on any agreeing backward list, including a physical
output. The second cost index can be any length chosen by the caller. -/
theorem uniform (fit : Fits c ρ δ) (hu : HasRate U 0) :
    HasRate (direct c U) (1-alpha c) ∧ HasRate (heated c U) (1-gamma c) ∧
    ∀ n L p (A : Basis p n) (y : Fin p → ℚ) (q : ℚ) (back : List (Frame n)),
      0 < q → Agreement A y q (confidence n) back →
      ∀ h ∈ (joint fair A y (confidence n) back).support, ∀ base addr,
      (GridSolve.allowed A (cold c n) q = true →
        measure base back (original A q (cold c n) (n-labels c n) addr) h * U n L ≤
          direct c U n L) ∧
      (GridSolve.allowed A (hot c n) q = true →
        measure base back (original A q (hot c n) (table n) addr) h * U n L ≤
          heated c U n L) := by
  refine ⟨direct_rate fit hu,hot_rate fit hu,?_⟩
  intro n L p A y q back pos law h mem base addr
  exact ⟨fun ok => (payment law pos ok _).weighted mem base addr _,
    fun ok => (payment law pos ok _).weighted mem base addr _⟩

/-- Original-wire endpoint for one cold request and one hot request.
The two grid memberships impose no ordering on the scales.
Either shifted target may use the stated price. -/
theorem scheduled (fit : Fits c ρ δ) (hf : HasRate F 0) (ht : HasRate T 0) :
    let coldCost := direct c (perItem F T)
    let hotCost := heated c (perItem F T)
    HasRate coldCost (1-alpha c) ∧ HasRate hotCost (1-gamma c) ∧
    ∀ p n (B : Basis p n) (t : Fin p → ℚ) (x : Tapes n),
      LinearIndependent ℚ B.col →
      let A := basis B x
      let L := (cvpBits B t).length
      (∀ q ∈ GridSolve.positions A (cold c n),
        Priced A t q RationalChart.Exact.zero (cold c n) (n-labels c n) L
          (backwards A q) F T (coldCost n L)) ∧
      ∀ q ∈ GridSolve.positions A (hot c n), ∀ u ∈ GridSolve.widths A, ∀ w : Fin n → Bool,
        let paid := fun y => Priced A y q (tolerance c n u) (hot c n) (table n) L
          (backwards A q) F T (hotCost n L)
        paid (queries A t w).1 ∧ paid (queries A t w).2 := by
  intro coldCost hotCost
  obtain ⟨coldRate,hotRate,_⟩ := scheduled_rates fit hf ht
  refine ⟨coldRate,hotRate,?_⟩
  intro p n B t x full A L
  exact ⟨fun _ hq => cold_request full t x hq F T,
    fun _ hq _ hu w => hot_request full t x hq hu w F T⟩

#print axioms release
#print axioms Priced.readback
#print axioms uniform
#print axioms scheduled

end CVPRelease.SpineBudget
