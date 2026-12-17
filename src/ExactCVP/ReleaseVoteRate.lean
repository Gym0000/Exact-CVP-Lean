import ExactCVP.ReleaseVoteEnter
import ExactCVP.ReleaseTilePrice
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseVoteRatePower
import ExactCVP.ReleaseVoteRateBoundary

/-!
# Physical vote prices for signed block queries

* `finite_bound` bounds both sums of the actual charges. `finite_split`
  keeps the smaller quadratic coefficient on guest time.
* `coefficient_eq` gives the cubic in one size argument. `finite_rate`
  transfers a uniform rate for the sum of square area and guest time.
* `padded_rate` and `task_rate` give a polynomial times the original
  side to the real power `3 - θ`. `padded_rate_of_degree` needs a solver
  inequality only at the side in use.
* `paddedCoefficient_rate` and `padded_hasRate` work in the original rank
  and input length. `triangle_rate` selects one common solver time bound.
* `placed_call` links the library entry to the returning majority loop
  in an arbitrary host. Its trial hypothesis concerns just the generated
  wire. The absolute PC in the price is the PC of the vote, 119 past the
  first instruction of the linked text.
-/

namespace CVPRelease.VoteRate

open LinftySVP.Algorithm CVP.Checks.AVW.Minimum
open VoteEnter (guestCharge charge window capacity)

/-- With original side width `s`, the padded side has width at most
`w + 3 + s`. The original side itself occurs only in the real power. -/
theorem paddedCoefficient_eq (K w s f c n : ℕ) :
    let D := 2*(w+4)
    let u := 1 + (w+3*s+1) + f + c + n + (K + 3*(w+3+s)) + (w+3+s)
    paddedCoefficient K w s f c n =
      coefficient u * D^2 + 16*(u+12)*(17188*u+79825) * (K*D^3) := rfl

/-- The measured height of a signed task supplies the height bound.
The three signed tables need only satisfy the given edge width. -/
theorem task_rate {N w K F p : ℕ} {β : Type*} {j : Truncate.Task N β}
    {T : ℕ → ℕ} {δ θ : ℝ} (Z : Program) (pc : ℕ)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) (hw : TilePrice.TaskWidth w j)
    (room : p + capacity (padSize N (height (encode j.ab j.bc j.ca))) ≤ F) :
    let h := height (encode j.ab j.bc j.ca)
    let P := padSize N h
    let g := guestCharge Z T (Signed.precision h) F p pc P
    let e := charge (window h P p) pc P
    let C := paddedCoefficient K w N.size (addressBits F) (addressBits pc) Z.length
    (↑(g.time + e.time) : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) ∧
    (↑(g.ticks + e.ticks) : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) :=
  padded_rate Z pc rate hθ hle hN (TilePrice.task_height_le hw) room

/-- A stand-alone triangle solver provides the same time function for
all side lengths, placements, heights and choices of the weakened saving.
The signed call contract includes the guest trials on every legal wire. -/
theorem triangle_rate {Z : Program} {δ : ℝ} (solver : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧ Signed.Calls Z T ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) ∧
      ∀ (θ : ℝ), 0 < θ → θ ≤ min δ 1 →
      ∀ (N w h F p pc : ℕ), 0 < N → h ≤ TilePrice.heightBound w N.size →
        p + capacity (padSize N h) ≤ F →
        let P := padSize N h
        let g := guestCharge Z T (Signed.precision h) F p pc P
        let e := charge (window h P p) pc P
        let C := paddedCoefficient K w N.size (addressBits F) (addressBits pc) Z.length
        (↑(g.time + e.time) : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) ∧
        (↑(g.ticks + e.ticks) : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) := by
  obtain ⟨T, K, pos, rate, calls⟩ := Signed.calls_of_triangle Z solver
  refine ⟨T, K, pos, calls, rate, ?_⟩
  intro θ hθ hle N w h F p pc hN hh room
  exact padded_rate Z pc rate hθ hle hN hh room

#print axioms HashBlock.program
#print axioms OutStream.stream
#print axioms VoteEnter.enter
#print axioms Install.code
#print axioms Verdict.code
#print axioms BoolCall.code
#print axioms Repeat.code
#print axioms VoteEnter.linked
#print axioms inputSize
#print axioms entryFactor
#print axioms workFactor
#print axioms coefficient
#print axioms paddedSize
#print axioms paddedFactor
#print axioms paddedCoefficient
#print axioms coefficient_eq
#print axioms paddedCoefficient_eq
#print axioms finite_split
#print axioms finite_bound
#print axioms wire_bound
#print axioms placed_call
#print axioms padded_rate_of_degree
#print axioms padded_rate
#print axioms task_rate
#print axioms triangle_rate
#print axioms finite_rate
#print axioms paddedCoefficient_rate
#print axioms padded_hasRate
#print axioms Boundary.minimum_log
#print axioms Boundary.minimum_counters
#print axioms Boundary.falling_time
#print axioms Boundary.dirty_votes

end CVPRelease.VoteRate
