import ExactCVP.ReleaseMoveOne
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseGramEnvelope
import ExactCVP.ReleaseMoveCount
import ExactCVP.ReleaseBatchCharge
import ExactCVP.ReleaseMovePriceBoundary

/-!
# Uniform movement prices in original CVP input parameters

* `uniform` gives the individual bounds, including the rate-zero reset.
  `exists_price` packages the sum into a single cost chosen before the input.
* `of_replay` supplies the arithmetic bounds even for unsuccessful tapes.
  `Bounds.dispatchPrice_le` includes the maximum over the physical branches.
  The clock is maximized over shorter wire lengths by `Rect.queryCap`.
* `release` charges a whole scheduled sequence, allowing each new frontier
  to depend on earlier draws. It covers the terminal frontier as well.
  `scaled` allows both addresses to vary freely within a larger interval.
* `placed`, `Bounds.reset_run` and `Bounds.repeatable` apply the prices to
  the existing draw and reset at arbitrary placements.

The total includes a reset after every draw. It counts only the draw and
reset images. The setup of the counters and any enclosing loop are separate.
-/

namespace CVPRelease.MovePrice

open Spec (Basis cvpBits)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost HasRate Schedule Fits hot alpha gamma)

variable {U F : Cost} {c : Schedule} {ρ δ : ℝ}

/-- The public budget and increment are independent of the ambient dimension,
basis, target, replay and numerical addresses. -/
theorem exists_price (S : Program) (hu : HasRate U ρ) (hf : HasRate F 0) (pc resetPC : ℕ) :
    ∃ U' D : Cost, HasRate U' (max 0 ρ) ∧ HasRate D 0 ∧
      ∀ {m n : ℕ} {A : Basis m n} (t : Fin m → ℚ), LinearIndependent ℚ A.col →
        ∀ (x : Greedy.Tapes n) (P o : ℕ),
          let L := (cvpBits A t).length
          let B := (Greedy.replay A x n).basis
          let M := GramRebase.matrix (GramRebase.current A t x n)
          let e : ℤ := Twice.inputDen A t
          let u := Moves.gridExponent B
          let h := Moves.height B u
          P.size ≤ F n L → o.size ≤ F n L →
          MoveOne.cost S U B M e P h pc o u + MoveOne.resetCost P h u e B resetPC ≤ U' n L ∧
          MoveOne.increment h B ≤ D n L := by
  refine ⟨budget S U F pc resetPC, incrementBudget, budget_rate hu hf S pc resetPC,
    incrementBudget_rate, ?_⟩
  intro m n A t full x P o L B M e u h hp ho
  have b := of_replay full t x n
  exact ⟨b.one_le hp ho S U pc resetPC, b.increment_le⟩

/-- Only the initial frontier and output need width bounds. The single step
hypothesis is the numerical upper bound supplied by `MoveOne.Run.cursor`
and `MoveOne.limit_eq`. The cost of the same fixed image works on every turn. -/
theorem release (S : Program) (fit : Fits c ρ δ) (hu : HasRate U ρ) (hf : HasRate F 0)
    (pc resetPC : ℕ) :
    let widths := grownBits c F
    let perDraw := budget S U widths pc resetPC
    let total := growingBudget c S U F pc resetPC
    HasRate incrementBudget 0 ∧ HasRate widths 0 ∧ HasRate perDraw (max 0 ρ) ∧
    HasRate total (132 * gamma c + max 0 ρ) ∧ HasRate total (1 - alpha c) ∧
    ∀ {m n : ℕ} {A : Basis m n} (t : Fin m → ℚ), LinearIndependent ℚ A.col →
      ∀ (x : Greedy.Tapes n) (P : ℕ → ℕ) (o : ℕ),
        let L := (cvpBits A t).length
        let B := (Greedy.replay A x n).basis
        let M := GramRebase.matrix (GramRebase.current A t x n)
        let e : ℤ := Twice.inputDen A t
        let u := Moves.gridExponent B
        let h := Moves.height B u
        let k := Moves.repetitions h (hot c n) 4
        let inc := MoveOne.increment h B
        let bill := fun i => MoveOne.cost S U B M e (P i) h pc o u +
          MoveOne.resetCost (P i) h u e B resetPC
        (P 0).size ≤ F n L → o.size ≤ F n L →
        (∀ i < k, P (i+1) ≤ MoveOne.limit (P i) h B) →
        inc ≤ incrementBudget n L ∧ k ≤ countBudget c n L ∧
        (P 0 + k * inc).size ≤ widths n L ∧
        (∀ i ≤ k, P i ≤ P 0 + i * inc ∧ (P i).size ≤ widths n L) ∧
        (∀ i < k, (MoveOne.limit (P i) h B).size ≤ widths n L ∧ bill i ≤ perDraw n L) ∧
        (∑ i ∈ Finset.range k, bill i) ≤ k * perDraw n L ∧
        k * perDraw n L ≤ total n L ∧
        (∑ i ∈ Finset.range k, bill i) ≤ total n L := by
  intro widths perDraw total
  have hw := grownBits_rate fit hf
  refine ⟨incrementBudget_rate, hw, budget_rate hu hw S pc resetPC,
    totalBudget_sharp fit hu hw S pc resetPC, growingBudget_rate fit hu hf S pc resetPC, ?_⟩
  intro m n A t full x P o L B M e u h k inc bill hp ho step
  have b := of_replay full t x n
  have all := fun i (hi : i ≤ k) => b.growth (c := c) P hp step le_rfl hi
  have out := ho.trans (le_grownBits c F n L)
  have sum := b.sum_le P (fun _ => o) (k := k) (fun i hi => (all i hi.le).2)
    (fun _ _ => out) S U pc resetPC
  have prod := b.product_le c S U widths pc resetPC
  exact ⟨b.increment_le, b.count_le c, b.frontier_size hp c, all,
    fun i hi => ⟨b.reservation (c := c) P hp step le_rfl hi,
      b.one_le (all i hi.le).2 out S U pc resetPC⟩, sum, prod, sum.trans prod⟩

/-- Fixed linear overhead in the actual initial address plus the full growth
is allowed for both sequences, with no recurrence required of either. -/
theorem scaled (S : Program) (fit : Fits c ρ δ) (hu : HasRate U ρ) (hf : HasRate F 0)
    (pc resetPC a d : ℕ) :
    let widths := scaledBits (grownBits c F) a d
    let total := totalBudget c S U widths pc resetPC
    HasRate widths 0 ∧ HasRate (budget S U widths pc resetPC) (max 0 ρ) ∧
    HasRate total (1 - alpha c) ∧
    ∀ {m n : ℕ} {A : Basis m n} (t : Fin m → ℚ), LinearIndependent ℚ A.col →
      ∀ (x : Greedy.Tapes n) (start : ℕ) (P o : ℕ → ℕ),
        let L := (cvpBits A t).length
        let B := (Greedy.replay A x n).basis
        let M := GramRebase.matrix (GramRebase.current A t x n)
        let e : ℤ := Twice.inputDen A t
        let u := Moves.gridExponent B
        let h := Moves.height B u
        let k := Moves.repetitions h (hot c n) 4
        let endAddr := a * (start + k * MoveOne.increment h B) + d
        start.size ≤ F n L → (∀ i < k, P i ≤ endAddr) → (∀ i < k, o i ≤ endAddr) →
        endAddr.size ≤ widths n L ∧
        (∑ i ∈ Finset.range k, (MoveOne.cost S U B M e (P i) h pc (o i) u +
          MoveOne.resetCost (P i) h u e B resetPC)) ≤ total n L := by
  intro widths total
  have hw := scaledBits_rate (grownBits_rate fit hf) a d
  refine ⟨hw, budget_rate hu hw S pc resetPC, totalBudget_rate fit hu hw S pc resetPC, ?_⟩
  intro m n A t full x start P o L B M e u h k endAddr hs hp ho
  have b := of_replay full t x n
  exact ⟨scaled_size (b.frontier_size hs c) le_rfl,
    b.scaled_total c a d start hs P o S U pc resetPC hp ho⟩

/- Fixed programs used by the charge formulas. -/
#print axioms MoveCount.text
#print axioms MoveCount.code
#print axioms MoveInit.fullText
#print axioms MoveOne.adapter
#print axioms MoveOne.frontText
#print axioms IssuedClip.dispatchProgram
#print axioms MoveOne.code
#print axioms MoveOne.resetText
#print axioms MoveOne.resetProgram

/- Public interfaces and endpoint checks. -/
#print axioms of_replay
#print axioms Bounds.increment_le
#print axioms Bounds.dispatchPrice_le
#print axioms Bounds.cost_le
#print axioms Bounds.resetCost_le
#print axioms uniform
#print axioms exists_price
#print axioms totalBudget_sharp
#print axioms grownBits_rate
#print axioms release
#print axioms scaled
#print axioms placed
#print axioms Bounds.reset_run
#print axioms Bounds.repeatable
#print axioms Boundary.nonmonotone
#print axioms Boundary.empty
#print axioms Boundary.negative
#print axioms Boundary.failed_growing

end CVPRelease.MovePrice
