import ExactCVP.ReleaseRoundRun
import ExactCVP.ReleaseTrialAggregate
import ExactCVP.ReleaseOrientRate
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseColdCache
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseRoundArenaLive
import ExactCVP.ReleaseRoundArenaBoundary

/-!
# A single additive arena for the outer trials

* `Plan.fees` pays for one pushed cold list, one push and cached setup
  followed by two separately pushed hot lists and the linked search,
  one fallback row, and no allocation at close. `Plan.ceiling` takes
  the table frontier and the actual occurrence counts.
* `release` derives the schedule and common bit bound from TrialTable.Ready
  for arbitrary greedy tapes. `from_table` and `ledger` also apply to a
  caller's own Core. The plan needs only the sizes of the two increments
  to have rate zero. The single-list grants have no address argument.
* `direct` and `paired` give the progressive interface at every Begin.
  `Inside` records the local interval, remaining charge and common width.
  The second push depends on the first returned address. The extra four
  cells can be split around the search, whose frame need not preserve 257.
* `Cold.output`, `Warm.cached`, `Warm.both`, `Search.placed` and
  `Search.back_data` apply to the actual published words and exits.
  `data_of_score` takes pointwise list digits and lengths, and
  `data_of_lists` derives those lengths from supported list outputs.
  `Started.cold_input` and `ColdInput.read` recover the one cold cache
  at every later visit, including after arbitrary previous answers.
* `prepare` puts the post-table cache and five-instruction scorer adapter
  before the unmodified RoundImage program. `execute` supplies the grants
  to a proof of RoundImage.Calls, with arbitrary host placement and the
  original TrialTable.walk law. The two body prices are external.
-/
namespace CVPRelease.RoundArena

open CVP.Parameters (Schedule HasRate Fits beta)
open RoundImage (Core Begin)
open LinftySVP.Algorithm (Program Memory State)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open TurnTable (Request)

variable {m n d F L : ℕ} {c : Schedule} {ρ δ : ℝ} {p : Plan} {r : Core m n}
    {rs : List Request} {old : Option (Coeff n)} {s z : State}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}

/-- A cold client receives its post-push width before it must bound the
actual list return. The whole increment remains available at F+38. -/
theorem direct (book : Allocated p L r) (e : Begin r rs d F r.growth.direct old s) :
    let ok := Inside p L r rs F r.growth.direct
    Cold p L r rs F ∧ ok F ∧ ok (F+1) ∧ ok (F+38) ∧
    F+38+p.cold n L+r.charge rs ≤ r.top ∧
    ∀ g, Advances (F+38) (p.cold n L) g → ok g := by
  have w := book.direct e
  exact ⟨w,w.push.left,w.push.point (by omega) (by omega),w.push.right,w.call.remaining,
    fun _ move => w.reached move⟩

/-- The two return witnesses are requested in order. This statement
allows all placements of the search cursor in the four-cell guard.
Each ok proof supplies the complete remaining-charge and address bound. -/
theorem paired (book : Allocated p L r) (e : Begin r rs d F r.growth.trial old s) :
    let ok := Inside p L r rs F r.growth.trial
    let k := HotSetup.cursor true (F+38) m n
    Warm p L r rs F ∧ ok F ∧ ok (F+1) ∧ ok (F+38) ∧
    k - (F+38) = setup n m ∧ ok k ∧ ok (k+1) ∧ ok (k+18) ∧
    ∀ g, Advances (k+18) (p.hot n L) g → ok g ∧ ok (g+1) ∧ ok (g+8) ∧
      ∀ h, Advances (g+8) (p.hot n L) h → ok h ∧ ok (h+4) ∧
        Paired p L r rs F h (h+4+OrientRate.G r.c p.B n L) ∧
        ∀ q : OrientFork.Request m n, Advances h guard q.F → Data p L r q →
          Search p L r rs F h q ∧ ok q.F ∧ ok (OrientLink.limit q) ∧
          OrientLink.limit q ≤ q.F + OrientRate.G r.c p.B n L ∧
          OrientLink.limit q ≤ F + r.growth.trial ∧
          OrientLink.limit q + r.charge rs ≤ r.top ∧
          (OrientLink.limit q).size ≤ p.width r.c n L := by
  intro ok k
  have w := book.paired e
  have low := w.outer.point (i := F+1) (by omega) (by omega)
  have parent := w.push.point (i := prepared F m n+1) (by omega) (by unfold firstBase; omega)
  refine ⟨w,w.outer.left,low,w.outer.right,setup_exact ..,w.setup.right,parent,w.push.right,?_⟩
  intro g first
  have next := w.second g first
  refine ⟨next.reached,next.push.point (by omega) (by unfold secondBase; omega),next.push.right,?_⟩
  intro h second
  have last := next.finish h second
  refine ⟨last.reached,last.guarded.right,last.area,?_⟩
  intro q pad data
  have search := last.search pad data.inputs
  exact ⟨search,search.entry,search.limit_inside,data.inputs.space,search.used.stop,
    search.used.remaining,search.used.bits⟩

/-- The public allocation theorem. The model may be instantiated before
choosing a host, branch images, prices or the contents of scorer scratch.
Z, T, the extra scorer width w and the source memory v do not enter the
numerical allocation. The physical instantiation is given by prepare. -/
theorem release (fit : Fits c ρ δ) (rates : Rates p) (full : LinearIndependent ℚ A.col)
    (ready : TrialTable.Ready c A t x us z) :
    let L := (cvpBits A t).length
    let f := (z.mem 212).toNat
    HasRate (p.width c) 0 ∧ HasRate (TrialTable.capacity c) (beta c) ∧
    Small (p.growth c) ∧
    ∀ (Z : Program) (T : ℕ → ℕ) (w : ℕ) (v : Memory),
      let r := model p c A t x z Z T w v
      Ledger p L r z.mem ∧
      r.floor = ColdCache.finish f m n ∧
      r.script = TurnTable.read z.mem ∧
      r.script.length = TrialTable.total (replay A x n).basis c ∧
      r.script.length ≤ InputBounds.W L * TrialTable.copies c n + 1 ∧
      r.script.length.size ≤ p.width c n L ∧
      r.top = r.floor + r.charge r.script ∧
      r.floor + r.charge r.script ≤ ColdCache.finish f m n + p.growth c n L ∧
      (r.floor + r.charge r.script).size ≤ p.width c n L ∧
      (∀ rs d F old s, Begin r rs d F r.growth.direct old s → Cold p L r rs F) ∧
      (∀ rs d F old s, Begin r rs d F r.growth.trial old s → Warm p L r rs F) ∧
      ∀ pc rs d F old s, RoundImage.Loop r pc (TurnTable.fallback :: rs) old s d F →
        Interval p L r rs F r.growth.fallback F (F+n) := by
  intro L f
  refine ⟨rates.width fit,TrialTable.capacity_rate fit,rates.growth fit,?_⟩
  intro Z T w v r
  have h : Ledger p L r z.mem := model_ledger p full ready Z T w v
  have count := h.descriptors.2.1
  rw [h.read] at count
  exact ⟨h,h.cache,h.read.symm,by rw [← h.read]; exact ready.image.counts.2.2.1,h.cap,count,
    h.endpoint,Nat.add_le_add h.cache.le h.growth,h.endpoint_size,
    fun _ _ _ _ _ e => h.toAllocated.direct e,fun _ _ _ _ _ e => h.toAllocated.paired e,
    fun _ _ _ _ _ _ e => h.toAllocated.fallback e⟩

-- Executable images and numerical bounds.
#print axioms ColdCache.text
#print axioms header
#print axioms headerCode
#print axioms RoundImage.program
#print axioms program
#print axioms HotSetup.text
#print axioms OrientLink.program
#print axioms setup
#print axioms guard
#print axioms Plan.fees
#print axioms Plan.ceiling
#print axioms Plan.growth
#print axioms Plan.width
#print axioms Plan.words
#print axioms Plan.headerWidth

-- Allocation, execution, and boundary clients.
#print axioms release
#print axioms direct
#print axioms paired
#print axioms from_table
#print axioms Allocated.ports
#print axioms Allocated.fallback
#print axioms Cold.output
#print axioms Warm.cached
#print axioms Warm.both
#print axioms Search.placed
#print axioms Search.back_data
#print axioms Search.saved_link
#print axioms CacheRun.library
#print axioms Header.library
#print axioms Started.action_count
#print axioms Started.cold_input
#print axioms ColdInput.read
#print axioms prepare
#print axioms model_law
#print axioms execute
#print axioms Boundary.empty_cold
#print axioms Boundary.empty_hot
#print axioms Boundary.no_repetition
#print axioms Boundary.multiplicity
#print axioms Boundary.zero_dimension
#print axioms Boundary.rectangle
#print axioms Boundary.carry
#print axioms Boundary.full_grants
#print axioms Boundary.split_guard
#print axioms Boundary.flat_search
#print axioms Boundary.large_width
#print axioms Boundary.relocate

end CVPRelease.RoundArena
