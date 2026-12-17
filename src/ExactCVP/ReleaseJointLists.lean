import ExactCVP.ReleaseFromRows
import ExactCVP.ReleaseRobustNet

/-!
# Lists using one hot movement stream and an arbitrary shared history

The exact error behavior of a decoded SVP call is left unrestricted.
Only its mass on shortest answers to legal matrices enters. The proof
uses one prefix of the same long stream for each of the scheduled calls.
The supplied history contains the actual suffix rows, not a sampling oracle.
-/
noncomputable section
namespace CVPRelease.JointLists
open CVP CVP.FixedMoves CVP.IntegerAveraging CVP.ListCard CVP.ParityMass CVP.Parameters
open GDD.Prob RationalChart

variable {p d m k i j a n u J R : ℕ} {ρ δ : ℝ} {c : CVP.Parameters.Schedule}
    (A : Spec.Basis p (15*d+m)) (hk : k ≤ 15*d+m) (t : Fin p → ℚ)
    (q margin : ℚ) (hA : LinearIndependent ℚ A.col)
    [DiscreteTopology (CommonTable.P (columnMap A) k)]
    {Θ : Type} (env : PMF Θ) (moves : Θ → List (Vec (15*d+m)))
    (rows : Θ → List (Vec (15*d+m-k)))

def used (J : ℕ) (θ : Θ) :=
  (moves θ).take (Moves.repetitions (Weak.height A (Moves.gridExponent A)) d J)

theorem success (K : NetTape.Service p (15*d+m))
    (honest : ∀ Q : Spec.Basis p (15*d+m), 0 < 15*d+m → LinearIndependent ℚ Q.col →
      (2:ℝ)/3 ≤ eventProb (K Q) {z | Spec.Shortest Q z})
    (fit : Fits c ρ δ) (ok : Regime.Valid c n) (dim : 15*d+m = n)
    (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n)
    (hq : 0 < q) (hδ : 0 ≤ margin)
    (tol : Real.pi / Real.log 2 * (margin:ℝ) ≤ d*(q:ℝ))
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (grid : ∃ v ∈ Grid.squares (Grid.matrixGrid A), q = (v.1:ℚ)/v.2)
    (proj : Next.ProjectionSpec (groupOf A) (columnMap A) (Real.sqrt (q:ℝ)) n i k)
    (depth : j+1 = 24*ell n*i)
    (reps : 32*(min n (a+18*d)+u) ≤ R)
    (stream : env.map moves = RobustNet.sample A K (Moves.gridExponent A) (hot c n) J)
    (bad : Set Θ)
    (complete : ∀ θ ∈ env.support, θ ∉ bad →
      TableReader.Complete A hk t hA (rows θ) n i (Real.sqrt (q:ℝ))) :
    let μ := FromRows.law A hk t q margin env (used A moves J) rows n i j a R
    (∀ ys ∈ μ.support, ys.length ≤ 2^(a+18*d)) ∧
      1 - (eventProb env bad + 1/(2:ℝ)^(J+2) + Real.exp (-(u:ℝ))) ≤
        eventProb μ {ys | Lists.Good A t margin d a ys} := by
  intro μ
  have large := ok.large fit
  obtain ⟨e,f⟩ := large.nested
  have low : 1 ≤ d := large.cold_pos.trans_le (Depth.cold_le_scheduled sched)
  have upper : d ≤ hot c n := by rcases sched with h|h|h <;> omega
  have budget : 132*d ≤ 15*d+m := by have := large.width; omega
  have room : 4*(15*d+m:ℕ)*Real.sqrt (q:ℝ) ≤ (2:ℝ)^Moves.gridExponent A := by
    obtain ⟨v,hv,eq⟩ := grid
    rw [eq]
    exact Moves.grid_room A hv
  have prefixLaw : env.map (used A moves J) = RobustNet.sample A K (Moves.gridExponent A) d J := by
    rw [← RobustNet.sample_take A K _ _ upper, ← stream, PMF.map_comp]
    rfl
  have miss := RobustNet.sample_failure A K honest hA hq low budget width.2.2 room J
  have fail := FromRows.failure (R:=R) (u:=u) A hk t q margin hA env (used A moves J) rows ok dim.le
    sched hq hδ tol width mass proj depth (by simpa only [dim] using reps) bad complete
  rw [prefixLaw, eventProb_compl] at fail
  exact ⟨fun _ hy => FromRows.length A hk t q margin env (used A moves J) rows hy,
    sub_le_comm.mp (fail.trans (add_le_add_left (add_le_add_right miss _) _))⟩

end CVPRelease.JointLists
