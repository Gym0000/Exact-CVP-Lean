import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseForestInput

/-!
# A finite list procedure with no external row or Gaussian supplier

The only effects are fair bits and the explicit SVP service. The second
interface permits preprocessing the long movement list once, before any
number of subsequent targets or label draws. The procedure here specifies
the output law, not the physical running time of sorting or arithmetic.
-/
namespace CVPRelease.ListProgram
open CVP CVP.IntegerAveraging CVP.Parameters CVP.ListCard CVP.ParityMass GDD.Prob
open ForestInput

variable {p n d a b : ℕ} {c : CVP.Parameters.Schedule} {S : FasterSVP.RAM.Program}
    {ρ δ : ℝ} (A : Spec.Basis p n) (t : Fin p → ℚ) (q margin : ℚ)

def finish (d a b : ℕ) (pair : ListLaw.Pairs n) :=
  CleanList.programByIds A t q margin d a (prefixOf A d b pair.1) pair.2

def program {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (service : Spec.Basis p n → M (Vec n)) (c : CVP.Parameters.Schedule) (d a b : ℕ) :=
  finish A t q margin d a b <$> ForestInput.join A t q bits service c d a b

def given {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (d a b : ℕ) (us : List (Vec n)) :=
  (fun xs => finish A t q margin d a b (us,xs)) <$> raw A t q bits d a b

def candidate {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (service : Spec.Basis p n → M (Vec n)) (c : CVP.Parameters.Schedule) (d a b : ℕ) :=
  CleanList.choose A t <$> program A t q margin bits service c d a b

theorem finish_eq (d a b : ℕ) :
    finish A t q margin d a b = ForestInput.finish A t q margin d a b := by
  funext x
  rw [finish,CleanList.programByIds_eq,CleanList.program_eq]
  rfl

theorem cap (d a b : ℕ) (pair : ListLaw.Pairs n) :
    (finish A t q margin d a b pair).length ≤ 2^(a+18*d) ∧
      ((finish A t q margin d a b pair).map NearTable.parity).Nodup := by
  rw [finish,CleanList.programByIds_eq]
  exact ⟨CleanList.program_length .., CleanList.program_parity ..⟩

noncomputable section

theorem factor (K : NetTape.Service p n) (c : CVP.Parameters.Schedule) (d a b : ℕ) :
    program A t q margin RecPlan.fair K c d a b =
      (moving A RecPlan.fair K c b).bind (given A t q margin RecPlan.fair d a b) := by
  unfold program given ForestInput.join
  simp only [PMF.monad_map_eq_map]
  change ((moving A RecPlan.fair K c b).bind (fun us =>
    (raw A t q RecPlan.fair d a b).map (Prod.mk us))).map (finish A t q margin d a b) = _
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext us
  rw [PMF.map_comp]
  rfl

def law (S : FasterSVP.RAM.Program) (T : Cost) (c : CVP.Parameters.Schedule) (d a b : ℕ) :=
  program A t q margin RecPlan.fair (NetCall.service S T) c d a b

theorem all_rows (S : FasterSVP.RAM.Program) (T : Cost) (c : CVP.Parameters.Schedule)
    (d a b : ℕ) {xs} (hx : xs ∈ (law A t q margin S T c d a b).support) :
    xs.length ≤ 2^(a+18*d) ∧ (xs.map NearTable.parity).Nodup ∧ xs.Nodup := by
  rw [law,program,PMF.monad_map_eq_map] at hx
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  have h := cap A t q margin d a b x
  exact ⟨h.1,h.2,List.Nodup.of_map _ h.2⟩

theorem success (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ) (ok : Regime.Valid c n)
    (ready : Projector.Ready A n) (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n)
    (hq : 0 < q) (hδ : 0 ≤ margin)
    (tol : Real.pi / Real.log 2 * (margin:ℝ) ≤ d*(q:ℝ))
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (grid : ∃ v ∈ Grid.squares (Grid.matrixGrid A), q = (v.1:ℚ)/v.2) (b : ℕ) :
    1-1/(2:ℝ)^b ≤ eventProb (law A t q margin S (Rect.cost hs) c d a b)
      {ys | Lists.Good A t margin d a ys} := by
  rw [law,program,PMF.monad_map_eq_map,finish_eq]
  obtain ⟨l,r⟩ := marginals A t q (NetCall.service S (Rect.cost hs)) c d a b
  exact coupled A t q margin hs fit ok ready sched hq hδ tol width mass grid _ l r

theorem cold_branch (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ)
    (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (hq : 0 < q)
    (width : Grid.Admissible (groupOf A) (cold c n) (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^(n-labels c n))
    (grid : ∃ v ∈ Grid.squares (Grid.matrixGrid A), q = (v.1:ℚ)/v.2) (b : ℕ) :
    1-1/(2:ℝ)^b ≤ eventProb
      (candidate A t q 0 RecPlan.fair (NetCall.service S (Rect.cost hs)) c
        (cold c n) (n-labels c n) b) {z | Spec.Nearest A t z} := by
  have tol : Real.pi / Real.log 2 * ((0:ℚ):ℝ) ≤ cold c n*(q:ℝ) := by
    rw [Rat.cast_zero,mul_zero]; positivity
  have h := success A t q 0 hs fit ok ready (Or.inr (Or.inr rfl)) hq le_rfl tol width mass grid b
  rw [candidate,PMF.monad_map_eq_map,eventProb_map]
  exact h.trans (eventProb_mono _ (fun _ hy => (CleanList.choose_good A t hy).2))

end
end CVPRelease.ListProgram
