import ExactCVP.ReleaseAdjacent
import ExactCVP.ReleaseLevelBits
import ExactCVP.ReleaseRegime
import ExactCVP.ReleaseMixedRadixAccounting
import ExactCVP.ReleaseMixedRadixTests

/-!
# Ordered mixed-radix enumeration after greedy projected SVP

* `decode_at` and `leaves_eq` give random access and exact list order for
  every table. `best` streams the codes and `pick_explore` identifies the
  first minimum, even on singular data.
* `prepare` clears the coordinates and the scoring problem once. The
  online loop `exhaustive` uses only integers. `scan_counts` counts its
  six kinds of visits exactly. `run` accepts the shared table directly.
* `transported` needs only independence, adjacency and a unimodular
  presentation. `of_change` also deduces widths from the original input
  for an exact size-reduced flag. `release` takes that flag from the
  existing successful transcript, with no restrictions on tie choices.
* `fallback` specializes to the failed rank test. Its cost functions are
  zero on the main branch. The visit budget starts at the shared table
  and ends at the integer transport. These are arithmetic scan counts,
  with no assertion about a particular RAM layout or instruction time.
-/

namespace CVPRelease.MixedRadix

open Spec CVPBase
open Tiny (Change Table table leafCount)
open Spine (Fits)

variable {m n L : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {U : Change n}

/-- Prepared integer selection and a single push to the original coordinates. -/
def run (A : Basis m n) (t : Fin m → ℚ) (g : Table m n) (U : Change n) : Coeff n :=
  let p := exhaustive units (prepare A t g)
  Tiny.push U p.1.vector

theorem run_eq (A : Basis m n) (t : Fin m → ℚ) (U : Change n) :
    run A t (table A) U = solve A t U := by
  rw [run,exhaustive_eq]
  rfl

/-- All input, preparation, path and scan bounds using a common input cap L.
The pointwise assertions keep the smaller actual dimensions and widths. -/
structure Bounds (A : Basis m n) (t : Fin m → ℚ) (U : Change n) (L : ℕ) : Prop where
  rows : m ≤ L
  change : ∀ i j, (U i j).natAbs.size ≤ L
  matrix : ∀ i j, Fits L (A i j)
  target : ∀ i, Fits L (t i)
  gsTarget : ∀ i, CoordinateBounds (table A) i t L
  gsColumn : ∀ i j, CoordinateBounds (table A) i (Tiny.col A j) L
  fields : Fields A t (table A) (fieldBits m n L)
  step : ∀ {a u z} (i : Fin n), Reach A t (table A) a (i.val+1) z u →
    StepBounds A t (table A) i z u (fieldBits m n L)
  candidate : ∀ a < leafCount n,
    let x := decode A t (table A) a
    let Y := pathBits n (fieldBits m n L)
    Bounded x Y ∧ ScoreBounds A t x L Y ∧ PushBounds U x L Y
  incumbent : ∀ r < leafCount n,
    let p := through units (prepare A t (table A)) r
    let Y := pathBits n (fieldBits m n L)
    p.1.index ≤ r ∧ p.1.index.size ≤ codeBits n ∧ Bounded p.1.vector Y ∧
      p.1.value.natAbs.size ≤ scoreBits m n L Y ∧ p.2 ≤ scanWork units m n ∧
      p.2.size + 1 ≤ wireWidth n L
  winnerWidth :
    let p := winner A t (table A)
    let Y := pathBits n (fieldBits m n L)
    Bounded p.vector Y ∧ p.value.natAbs.size ≤ scoreBits m n L Y ∧
      PushBounds U p.vector L Y
  common : operandBits m n L L ≤ wireWidth n L
  work : visits m n ≤ totalWork n L

/-- An independent presentation can also be used with directly supplied
widths. This part needs neither adjacency nor a determinant condition. -/
theorem bounds (ha : LinearIndependent ℚ A.col) (hm : m ≤ L)
    (hb : ∀ i j, Fits L (A i j)) (ht : ∀ i, Fits L (t i))
    (hu : ∀ i j, (U i j).natAbs.size ≤ L) : Bounds A t U L := by
  have hf := fields A t ha hb ht
  exact ⟨hm,hu,hb,ht,coordinate_bounds ha hb ht,
    fun i j => coordinate_bounds ha hb (v := Tiny.col A j) (fun r => hb r j) i,hf,
    fun i h => step_bounds hf i h,fun _ h => every_score hf hb ht hu h,
    fun _ h => incumbent_bounds hf hb ht hm h,winner_bounds hf hb ht hu,
    operand_le hm le_rfl le_rfl n,visits_le hm n⟩

/-- Actual coefficients, first minimum, every tied optimum, and bit budgets
charged to B and t. The only encoded answer is the final pushed vector. -/
structure Certificate (B A : Basis m n) (t : Fin m → ℚ) (U : Change n) : Prop where
  solution : Solution B A t U
  bounds : Bounds A t U (cvpBits B t).length
  exact : Nearest B t (run A t (table A) U)
  encoded : reply A t U = answer (run A t (table A) U)
  output : (reply A t U).length ≤ n * (cvpBits B t).length + 1

theorem of_change (hb : LinearIndependent ℚ B.col)
    (coord : A = B * U.map (Int.castRingHom ℚ)) (hu : |U.det| = 1)
    (flag : Adjacent.ExactFlag A) (small : IsSizeReduced A) (t : Fin m → ℚ) :
    Certificate B A t U := by
  have sol := greedy t hb coord hu flag small
  obtain ⟨hU,hA,ht⟩ := input_widths hb coord hu flag small t
  have b := bounds (Tiny.change_independent hb coord hu)
    (Wire.cvpBits_rows_le_length B t) hA ht hU
  refine ⟨sol,b,?_,?_,?_⟩
  · rw [run_eq]
    exact sol.nearest
  · rw [run_eq,reply_eq]
  · rw [reply_eq]
    exact ShortBits.nearest_answer_length_rank B t hb sol.nearest

/-- The transcript is evaluated at the actual successive queries. Even
rank zero uses this same interface, with an empty transcript. -/
theorem release (hb : LinearIndependent ℚ B.col) {cs : FlagStep.Changes n}
    (hs : FlagStep.SuccessfulThrough B cs n) (t : Fin m → ℚ) :
    let s := FlagStep.run B cs n
    Certificate B s.basis t s.change := by
  obtain ⟨_,hr,hu,small,_⟩ := FlagStep.run_spec hb hs
  exact of_change hb hr.coordinates hu (fun i => (FlagStep.run_minimal hs i).2) small t

/-- Each retained first-column image is the corresponding row of the
Gram–Schmidt table of the final presentation. This identity even holds
for a failed transcript. -/
theorem shared_table (B : Basis m n) (cs : FlagStep.Changes n) (g : Table m n)
    (hg : ∀ i, g i = RationalChart.Exact.point (FlagStep.queryAt B cs i)
      ((cs i).col (FlagStep.first i))) : g = table (FlagStep.run B cs n).basis := by
  funext i
  rw [Tiny.table_eq, ← RationalChart.Exact.gs_eq, FlagStep.run_gs, hg,
    RationalChart.Exact.point_eq]
  rfl

/-- A caller retaining the pivot images may pass them directly to the
integer scan, with the same stable answer in the original coefficients. -/
theorem reuse (hb : LinearIndependent ℚ B.col) {cs : FlagStep.Changes n}
    (hs : FlagStep.SuccessfulThrough B cs n) (t : Fin m → ℚ) (g : Table m n)
    (hg : ∀ i, g i = RationalChart.Exact.point (FlagStep.queryAt B cs i)
      ((cs i).col (FlagStep.first i))) :
    let s := FlagStep.run B cs n
    (Tiny.Request.mk s.basis t s.change).eval = some (run s.basis t g s.change) ∧
      Nearest B t (run s.basis t g s.change) := by
  rw [shared_table B cs g hg]
  have cert := release hb hs t
  exact ⟨cert.solution.accepted.trans (congrArg some (run_eq _ _ _).symm),cert.exact⟩

/-- Uniform exceptional-branch costs. The constants depend on the fixed
schedule, independently of the bit length, transcript and target. -/
theorem fallback {c : CVP.Parameters.Schedule} {ρ δ : ℝ} (hc : CVP.Parameters.Fits c ρ δ) :
    CVP.Parameters.HasRate (restricted c totalWork) 0 ∧
    CVP.Parameters.HasRate (restricted c wireWidth) 0 ∧
    (∀ d : ℕ, CVP.Parameters.HasRate
      (restricted c (fun n l => totalWork n l * wireWidth n l ^ d)) 0) ∧
    ∀ {m n : ℕ} (B : Basis m n) (t : Fin m → ℚ) (cs : FlagStep.Changes n),
      Regime.main c n = false → LinearIndependent ℚ B.col →
      FlagStep.SuccessfulThrough B cs n →
      let s := FlagStep.run B cs n
      let l := (cvpBits B t).length
      Certificate B s.basis t s.change ∧
        visits m n ≤ restricted c totalWork n l ∧
        operandBits m n l l ≤ restricted c wireWidth n l := by
  refine ⟨total_rate hc,width_rate hc,polynomial_rate hc,?_⟩
  intro m n B t cs h hb hs s l
  have cert := release hb hs t
  rw [restricted_eq _ h,restricted_eq _ h]
  exact ⟨cert,cert.bounds.work,cert.bounds.common⟩

-- The public programs, including both ways to perform a stable exhaustive scan.
#print axioms decode
#print axioms best
#print axioms prepare
#print axioms integerLoop
#print axioms integerScore
#print axioms exhaustive
#print axioms run
#print axioms solve
#print axioms reply
#print axioms evaluate
#print axioms fromTranscript
#print axioms residual
#print axioms record
#print axioms rest
#print axioms prepareRow
#print axioms countedDot
#print axioms cell
#print axioms visit
#print axioms online
#print axioms digitWork
#print axioms rowWork
#print axioms candidateWork
#print axioms units
#print axioms centerBits

-- Key correctness, height, cost and end-to-end statements.
#print axioms leaves_eq
#print axioms first_min
#print axioms pick_explore
#print axioms transported
#print axioms step_bounds
#print axioms center_height
#print axioms every_score
#print axioms input_widths
#print axioms exhaustive_eq
#print axioms scan_counts
#print axioms run_eq
#print axioms bounds
#print axioms of_change
#print axioms release
#print axioms shared_table
#print axioms reuse
#print axioms fallback

end CVPRelease.MixedRadix
