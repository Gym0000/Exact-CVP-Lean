import ExactCVP.ReleaseGeneralForest

/-!
# Scheduled lists in ordinary coordinates

The driver runs the movement procedure once. It may subsequently supply
any of the scheduled prefixes to any finite number of forests. The tape
source is queried only with concrete natural lengths.
-/
namespace CVPRelease.ForestInput
open CVP CVP.IntegerAveraging CVP.Parameters CVP.ListCard CVP.ParityMass GDD.Prob

variable {p n a d b : ℕ} {c : CVP.Parameters.Schedule}
    {S : FasterSVP.RAM.Program} {ρ δ : ℝ}
    (A : Spec.Basis p n) (t : Fin p → ℚ) (q margin : ℚ)

def count (n b : ℕ) := 32 * (n + (b+2))

def moving {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (service : Spec.Basis p n → M (Vec n)) (c : CVP.Parameters.Schedule) (b : ℕ) :=
  let u := Moves.gridExponent A
  RobustNet.program A u (hot c n) b (bits (NetTape.length n (Moves.height A u))) service

def prefixOf (d b : ℕ) : List (Vec n) → List (Vec n) :=
  List.take (Moves.repetitions (Moves.height A (Moves.gridExponent A)) d b)

def raw {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M) (d a b : ℕ) :=
  GeneralForest.run bits d A t q a (count n b) (b+2)

def join {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (service : Spec.Basis p n → M (Vec n)) (c : CVP.Parameters.Schedule) (d a b : ℕ) :=
  moving A bits service c b >>= fun us => Prod.mk us <$> raw A t q bits d a b

noncomputable section

def finish (d a b : ℕ) (pair : ListLaw.Pairs n) :=
  Lists.finish A t q margin d a (prefixOf A d b pair.1) pair.2

theorem moving_law (K : NetTape.Service p n) (c : CVP.Parameters.Schedule) (b : ℕ) :
    moving A RecPlan.fair K c b = RobustNet.sample A K (Moves.gridExponent A) (hot c n) b := by
  rw [← RobustNet.program_law,moving,Draw.fairBits_uniform]
  rfl

theorem marginals (K : NetTape.Service p n) (c : CVP.Parameters.Schedule) (d a b : ℕ) :
    let μ := join A t q RecPlan.fair K c d a b
    μ.map Prod.fst = RobustNet.sample A K (Moves.gridExponent A) (hot c n) b ∧
      μ.map Prod.snd = raw A t q RecPlan.fair d a b := by
  intro μ
  have eq : μ = Cold.extend (moving A RecPlan.fair K c b)
      (fun _ => raw A t q RecPlan.fair d a b) := by
    simp only [μ,join,PMF.monad_map_eq_map,Cold.extend]
    rfl
  rw [eq, Cold.extend_fst,moving_law]
  refine ⟨rfl,?_⟩
  simp only [Cold.extend,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.bind_const]
  exact PMF.map_id _

theorem prefix_eq (A : Spec.Basis p n) (d b : ℕ) :
    prefixOf A d b =
      List.take (α := Vec n) (Moves.repetitions (Weak.height A (Moves.gridExponent A)) d b) :=
  congrArg (fun H => List.take (α := Vec n) (Moves.repetitions H d b))
    (Moves.height_eq A (Moves.gridExponent A))

theorem prefix_law (K : NetTape.Service p n) {D : ℕ} (hd : d ≤ D) (b : ℕ) :
    (RobustNet.sample A K (Moves.gridExponent A) D b).map (prefixOf A d b) =
      RobustNet.sample A K (Moves.gridExponent A) d b := by
  exact (congrArg (fun f => (RobustNet.sample A K (Moves.gridExponent A) D b).map f)
    (prefix_eq A d b)).trans (RobustNet.sample_take A K (Moves.gridExponent A) b hd)

theorem preimage_failure {α β : Type} {μ : PMF α} {ν : PMF β} {f : α → β}
    (h : μ.map f = ν) (D : Set β) :
    eventProb μ (f ⁻¹' D)ᶜ = eventProb ν Dᶜ := by
  subst ν
  rw [eventProb_map]
  rfl

theorem miss_net (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ)
    (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n)
    (hq : 0 < q)
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (grid : ∃ v ∈ Grid.squares (Grid.matrixGrid A), q = (v.1:ℚ)/v.2)
    (μ : PMF (ListLaw.Pairs n))
    (net : μ.map Prod.fst = RobustNet.sample A (NetCall.service S (Rect.cost hs))
      (Moves.gridExponent A) (hot c n) b) :
    eventProb (μ.map Prod.fst) (prefixOf A d b ⁻¹' {us | NetDepth.Covered A d q us})ᶜ ≤
      1/(2:ℝ)^(b+2) := by
  have large := ok.large fit
  obtain ⟨e,f⟩ := large.nested
  have low : 1 ≤ d := large.cold_pos.trans_le (Depth.cold_le_scheduled sched)
  have upper : d ≤ hot c n := by rcases sched with h|h|h <;> omega
  have budget : 132*d ≤ n := by have := large.width; omega
  have room : 4*n*Real.sqrt (q:ℝ) ≤ (2:ℝ)^Moves.gridExponent A := by
    obtain ⟨v,hv,eq⟩ := grid
    rw [eq]
    exact Moves.grid_room A hv
  have eq := congrArg (fun θ => PMF.map (prefixOf A d b) θ) net
  have equal := preimage_failure (eq.trans (prefix_law A _ upper b)) {us | NetDepth.Covered A d q us}
  apply equal.trans_le
  exact RobustNet.sample_failure A _ (NetCall.honest hs) ready.independent hq low budget
    width.2.2 room b

theorem combine (μ : PMF (ListLaw.Pairs n))
    (failed : eventProb (μ.map Prod.snd) {xs | GeneralForest.Useful A t q margin d a xs}ᶜ ≤
      1/(2:ℝ)^(b+2) + Real.exp (-((b+2:ℕ):ℝ)))
    (miss : eventProb (μ.map Prod.fst) (prefixOf A d b ⁻¹' {us | NetDepth.Covered A d q us})ᶜ ≤
      1/(2:ℝ)^(b+2)) :
    1-1/(2:ℝ)^b ≤ eventProb (μ.map (finish A t q margin d a b))
      {ys | Lists.Good A t margin d a ys} := by
  have er := ListLaw.joint_error μ _ _ (finish A t q margin d a b)
    {ys | Lists.Good A t margin d a ys} failed miss (fun _ h h' => h _ h')
  rw [eventProb_compl] at er
  have small := GDD.Sampling.exp_neg_nat_le_half_pow (b+2)
  rw [one_div_pow] at small
  apply sub_le_comm.mp
  refine er.trans ((add_le_add_left (add_le_add_right small _) _).trans ?_)
  rw [pow_add]
  have hb : 0 < (2:ℝ)^b := by positivity
  field_simp
  norm_num

theorem coupled (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ)
    (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n)
    (hq : 0 < q) (hδ : 0 ≤ margin)
    (tol : Real.pi / Real.log 2 * (margin:ℝ) ≤ d*(q:ℝ))
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (grid : ∃ v ∈ Grid.squares (Grid.matrixGrid A), q = (v.1:ℚ)/v.2)
    (μ : PMF (ListLaw.Pairs n))
    (net : μ.map Prod.fst = RobustNet.sample A (NetCall.service S (Rect.cost hs))
      (Moves.gridExponent A) (hot c n) b)
    (forest : μ.map Prod.snd = raw A t q RecPlan.fair d a b) :
    1-1/(2:ℝ)^b ≤ eventProb (μ.map (finish A t q margin d a b))
      {ys | Lists.Good A t margin d a ys} := by
  have reps : 32*(min n (a+18*d)+(b+2)) ≤ count n b :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left ..) _)
  have failed := GeneralForest.hit fit p n d A t q margin a (b+2) _ (b+2)
    ok ready sched hq hδ tol width mass reps
  change eventProb (raw A t q RecPlan.fair d a b) _ ≤ _ at failed
  rw [← forest] at failed
  have miss := miss_net A q hs fit ok ready sched hq width grid μ net
  exact combine A t q margin μ failed miss

end
end CVPRelease.ForestInput
