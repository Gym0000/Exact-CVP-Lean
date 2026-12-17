import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseTreeTailRate
import ExactCVP.ReleaseVacantRate
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseAuxLedgerBoundary

/-!
# Auxiliary ledger for the fixed list spine

For R = SpineBudget.rowLimit n d, the fee of one emission is
(R+1) * (header b + frame b + LayerPrice.R b + 4*U).
The three individual setup prices each use one unit. The forest and
completion use at most 3R and R+1 units. The header and the caller frame
are charged once in the sharper estimate Split.detailed.

* Components names the six local worker obligations. The inner PC in
  this structure is the slot PC plus 31. Split adds the caller fields and
  the separate allocation estimate. Split.charge_le consumes these facts.
* Calls and Across restrict the obligations to actual requests with the
  incoming allocation invariant. Inputs exposes the components independently.
  job_bounds and saved_le supply the row, rank and spill bounds.
* request_budget, descent_budget and list_budget produce the original
  budgets. common_budget and inputs_of_local allow larger common bounds.
  run_of_split accepts per-job row and rank bounds directly.
* positioned proves relocation of the existing image. request_prefix
  provides the two deterministic library runs inside a real invocation.
  run uses the exact ListSpine.price. release also bounds the complete
  traversal, its exit frame, its physical readback and the continuation.
* scalar_rate and listScalar_rate use only two rate-zero families.
  fee_rate, listFee_rate and scheduled retain the original cut saving.

Build the ReleaseAuxLedger suffixes Arithmetic, Charge, Request, Placement,
List, Widths, Driver, Rates, Physical, Boundary, then this entry.
-/
namespace CVPRelease.AuxLedger

open LinftySVP.Algorithm (Program State bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open ListSpine (Entry Ready variance price law ceiling)
open SpineBudget (rowLimit residual volume)
open RootReturn (Data)
open FlagImage (Stage)
open RiseLoop (free)
open CVP.Parameters (Cost HasRate)

variable {m n H g a b U unit grow : ℕ} {D : Data m n} {P : Program} {s z : State}

/-- On each actual request the same scalar bounds both the published
child count and the two target words. The allocation estimate controls
the post-worker pointer with one carry bit. -/
theorem visits (entry : Entry D H g a s) (sizes : Sizes D H s.pc grow b)
    (allowed : GridSolve.allowed D.A D.d (variance D) = true)
    (h : Inputs D H g a unit grow P s b U) :
    Across D H g a unit grow P s fun {j} ok u =>
      j.rows.length ≤ rowLimit n D.d ∧ j.cur.cols ≤ residual n D.d ∧
      (AuxSeal.args ok).slots ≤ rowLimit n D.d ∧ volume (AuxSeal.args ok) ≤ rowLimit n D.d*3 ∧
      bits (j.rows.length : ℤ) ≤ b ∧ SpineRise.Fits (marginBits b) j.margin ∧
      AuxPublish.width (AuxSeal.problem ok) (j.rows.length : ℤ) ≤ 7*b + 2*marginBits b ∧
      RiseFrame.savedWidth u.mem ≤ b ∧ (free u.mem).size ≤ b ∧
      (AuxSeal.last ok).size ≤ b+1 ∧ AuxSeal.charge ok (free u.mem) P.length u ≤ fee n D.d b U := by
  intro v pc r i hi xs u req high limit
  let ok := (AuxRequest.facts r.original req high).1
  have split := h.split sizes.den sizes.increment v pc r i hi xs u req high limit
  obtain ⟨rows,rank⟩ := job_bounds r.original allowed req
  obtain ⟨slots,vol⟩ := multiplicities ok rank
  have prior := prior_fits entry sizes hi xs u
  exact ⟨rows,rank,slots,vol,split.layer.count,(margin_count ok sizes.rank prior).2.2,
    publish_width ok split.layer prior,split.saved,split.start_bits,split.end_bits,
    split.charge_le rows rank⟩

/-- The value stored in the exit registers and table agrees pointwise
with the semantic value at this very exit. -/
theorem readback {ys : ListSpine.children D} (out : Ready D H g a grow s ys z) :
    RiseLoop.readRows (SpineLaw.rank D.A (variance D)) z.mem = ys := by
  obtain ⟨_,ch,_,_,_,_,data⟩ := out.data
  have base : RiseLoop.base z.mem = ch := by
    rw [RiseLoop.base,data.base,Int.toNat_natCast]
  rw [RiseLoop.readRows,base,data.count,Int.toNat_natCast]
  exact (congrArg List.ofFn (funext fun i => funext (data.child i))).trans (List.ofFn_get ys)

/-- Full consumer. The price and cap apply to the same distribution of
machine executions, with the same placement, state, ticks and row law. -/
theorem release (entry : Entry D H g a s) (sizes : Sizes D H s.pc grow b)
    (allowed : GridSolve.allowed D.A D.d (variance D) = true)
    (h : Inputs D H g a (fee n D.d b U) grow P s b U)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc)) :
    let unit := fee n D.d b U
    let actual := price D H g a unit grow s.pc
    let cap := listFee n D.d b U
    let read := RiseLoop.readRows (SpineLaw.rank D.A (variance D))
    ListSpine.Budget D H g a unit grow P s ∧ actual ≤ cap ∧
    ∃ μ, Stage P s actual (law D)
        (fun ys z => z.pc = s.pc+5459 ∧ Ready D H g a grow s ys z) μ ∧
      Stage P s cap (law D)
        (fun ys z => z.pc = s.pc+5459 ∧ Ready D H g a grow s ys z) μ ∧
      μ.map (fun e => read e.state.mem) = law D ∧
      (∀ e ∈ μ.support, read e.state.mem = e.value ∧
        e.ticks ≤ cap ∧ e.state.time ≤ s.time+cap ∧
        e.state ∈ (LinftySVP.Algorithm.run P e.ticks s).support ∧
        SameOutside (changes H (ceiling D H g a grow)) s.mem e.state.mem) ∧
      ∀ N ≥ cap, LinftySVP.Algorithm.run P N s =
        μ.bind (fun e => LinftySVP.Algorithm.run P (N-e.ticks) e.state) := by
  intro unit actual cap read
  have budget := list_budget allowed sizes.den sizes.increment le_rfl h
  have limit := price_le entry sizes U
  obtain ⟨μ,path,dist⟩ := ListSpine.run positioned entry budget site
  have seg := path.segment.weaken limit
  refine ⟨budget,limit,μ,path,⟨seg,path.law,?_⟩,dist,?_,seg.resume⟩
  · intro e he
    have r := path.post e he
    exact ⟨r.1,r.2.trans (Nat.add_le_add_left limit _)⟩
  · intro e he
    obtain ⟨⟨_,out⟩,time⟩ := path.post e he
    exact ⟨readback out,seg.bounded e he,time.trans (Nat.add_le_add_left limit _),
      seg.physical e he,final_frame entry out⟩

/-- Families of actual prices can select a different instance, entry,
placement and allocation bound at each pair of input indices. -/
theorem measured_rate {B W T : Cost} {cut exponent : ℕ → ℕ} {r : ℝ}
    (red : SpineBudget.Reduction cut exponent r) (hb : HasRate B 0) (hw : HasRate W 0)
    (measured : ∀ n L, ∃ m, ∃ D : Data m n, ∃ H g a grow s, D.d = cut n ∧
      Entry D H g a s ∧ Sizes D H s.pc grow (B n L) ∧
      T n L ≤ price D H g a (fee n D.d (B n L) (W n L)) grow s.pc) :
    HasRate T (1-16*r) := by
  refine (listFee_rate red hb hw).mono fun n L => ?_
  obtain ⟨m,D,H,g,a,grow,s,eq,e,h,le⟩ := measured n L
  rw [← eq]
  exact le.trans (price_le e h _)

#print axioms ListSpine.program
#print axioms AuxRequest.program
#print axioms AuxSeal.wrapped
#print axioms scalar
#print axioms fee
#print axioms listScalar
#print axioms listFee
#print axioms Split.charge_le
#print axioms request_budget
#print axioms descent_budget
#print axioms list_budget
#print axioms run
#print axioms visits
#print axioms readback
#print axioms release
#print axioms measured_rate

end CVPRelease.AuxLedger
