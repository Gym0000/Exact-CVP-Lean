import ExactCVP.ReleaseForest
import ExactCVP.ReleaseNetCall

/-!
# From actual decoded shortest-vector replies to a corrected list

Only two marginals are needed. The movement tape and the complete forest
may be coupled arbitrarily as long as they have those laws. In particular,
there is no conditional-independence requirement on an accepted table.
-/
noncomputable section
namespace CVPRelease.ListLaw
open CVP CVP.ListCard CVP.IntegerAveraging CVP.Parameters CVP.ParityMass GDD.Prob

variable {p d m n a u b R J : ℕ} {c : CVP.Parameters.Schedule}
    {S : FasterSVP.RAM.Program} {ρ δ : ℝ}
    (A : Spec.Basis p (15*d+m)) (t : Fin p → ℚ) (q margin : ℚ)

abbrev Pairs (n : ℕ) := List (Vec n) × List (Vec n)

def post (a J : ℕ) (p : Pairs (15*d+m)) :=
  Lists.finish A t q margin d a
    (p.1.take (Moves.repetitions (Weak.height A (Moves.gridExponent A)) d J)) p.2

theorem length (a J : ℕ) (μ : PMF (Pairs (15*d+m)))
    {ys} (hy : ys ∈ (μ.map (post A t q margin a J)).support) :
    ys.length ≤ 2^(a+18*d) := by
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact Lists.finish_length ..

theorem joint_error {α β γ : Type} (μ : PMF (α × β)) (L : Set α) (R : Set β)
    (post : α × β → γ) (G : Set γ) {l r : ℝ}
    (right : eventProb (μ.map Prod.snd) Rᶜ ≤ r)
    (left : eventProb (μ.map Prod.fst) Lᶜ ≤ l)
    (good : ∀ x : α × β, x.2 ∈ R → x.1 ∈ L → post x ∈ G) :
    eventProb (μ.map post) Gᶜ ≤ r + l := by
  rw [eventProb_map] at right left ⊢
  refine (eventProb_mono μ ?_).trans
    ((eventProb_union_le μ _ _).trans (add_le_add right left))
  intro x hx
  by_contra h
  apply hx
  apply good
  · by_contra e; exact h (.inl e)
  · by_contra e; exact h (.inr e)

theorem coupled (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ)
    (ok : Regime.Valid c n) (dim : 15*d+m = n) (ready : Projector.Ready A n)
    (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n)
    (hq : 0 < q) (hδ : 0 ≤ margin)
    (tol : Real.pi / Real.log 2 * (margin:ℝ) ≤ d*(q:ℝ))
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (grid : ∃ v ∈ Grid.squares (Grid.matrixGrid A), q = (v.1:ℚ)/v.2)
    (reps : 32*(min (15*d+m) (a+18*d)+u) ≤ R)
    (μ : PMF (Pairs (15*d+m)))
    (net : μ.map Prod.fst = RobustNet.sample A (NetCall.service S (Rect.cost hs))
      (Moves.gridExponent A) (hot c n) J)
    (forest : μ.map Prod.snd = Forest.program A t q RecPlan.fair n a R b) :
    eventProb (μ.map (post A t q margin a J)) {ys | Lists.Good A t margin d a ys}ᶜ ≤
      1/(2:ℝ)^b + Real.exp (-(u:ℝ)) + 1/(2:ℝ)^(J+2) := by
  have large := ok.large fit
  obtain ⟨e,f⟩ := large.nested
  have low : 1 ≤ d := large.cold_pos.trans_le (Depth.cold_le_scheduled sched)
  have upper : d ≤ hot c n := by rcases sched with h|h|h <;> omega
  have budget : 132*d ≤ 15*d+m := by have := large.width; omega
  have room : 4*(15*d+m:ℕ)*Real.sqrt (q:ℝ) ≤ (2:ℝ)^Moves.gridExponent A := by
    obtain ⟨v,hv,eq⟩ := grid
    rw [eq]
    exact Moves.grid_room A hv
  have badNet := RobustNet.sample_failure A _ (NetCall.honest hs)
    ready.independent hq low budget width.2.2 room J
  let take := List.take (α:=Vec (15*d+m)) (Moves.repetitions
    (Weak.height A (Moves.gridExponent A)) d J)
  have miss : eventProb (μ.map Prod.fst) (take ⁻¹' {us | NetDepth.Covered A d q us})ᶜ ≤
      1/(2:ℝ)^(J+2) := by
    rw [net]
    change eventProb _ (take ⁻¹' {us | NetDepth.Covered A d q us}ᶜ) ≤ _
    rw [← eventProb_map, RobustNet.sample_take A _ _ _ upper]
    exact badNet
  refine joint_error μ (take ⁻¹' {us | NetDepth.Covered A d q us})
    {xs | Forest.Useful A t q margin a xs} _ _ ?_ miss ?_
  · rw [forest]
    exact Forest.hit A t q margin ok ready sched hq hδ tol width mass reps b
  · intro z h h'
    exact h _ h'

/-- Disjoint additional randomness is one way to realize the joint law. -/
def experiment (S : FasterSVP.RAM.Program) (T : Cost) (c : CVP.Parameters.Schedule)
    (n a R b J : ℕ) :=
  let U := Moves.gridExponent A
  let ν := RobustNet.program A U (hot c n) J
    (Draw.fairBits (NetTape.length (15*d+m) (Moves.height A U))) (NetCall.service S T)
  Cold.extend ν (fun _ => Forest.program A t q RecPlan.fair n a R b)

theorem independent (S : FasterSVP.RAM.Program) (T : Cost) (c : CVP.Parameters.Schedule)
    (n a R b J : ℕ) :
    let μ := experiment A t q S T c n a R b J
    μ.map Prod.fst = RobustNet.sample A (NetCall.service S T) (Moves.gridExponent A) (hot c n) J ∧
    μ.map Prod.snd = Forest.program A t q RecPlan.fair n a R b := by
  intro μ
  constructor
  · exact (Cold.extend_fst ..).trans (RobustNet.program_law ..)
  · unfold μ experiment Cold.extend
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.bind_const]
    exact PMF.map_id _

theorem success (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ)
    (ok : Regime.Valid c n) (dim : 15*d+m = n) (ready : Projector.Ready A n)
    (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n)
    (hq : 0 < q) (hδ : 0 ≤ margin)
    (tol : Real.pi / Real.log 2 * (margin:ℝ) ≤ d*(q:ℝ))
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (grid : ∃ v ∈ Grid.squares (Grid.matrixGrid A), q = (v.1:ℚ)/v.2)
    (b : ℕ) :
    let R := 32*(n+(b+2))
    let μ := (experiment A t q S (Rect.cost hs) c n a R (b+2) b).map (post A t q margin a b)
    (∀ ys ∈ μ.support, ys.length ≤ 2^(a+18*d)) ∧
      1-1/(2:ℝ)^b ≤ eventProb μ {ys | Lists.Good A t margin d a ys} := by
  intro R μ
  obtain ⟨left,right⟩ := independent A t q S (Rect.cost hs) c n a R (b+2) b
  have reps : 32*(min (15*d+m) (a+18*d)+(b+2)) ≤ R :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right ((min_le_left ..).trans dim.le) _)
  have failure := coupled A t q margin hs fit ok dim ready sched hq hδ tol width mass grid reps
    _ left right
  rw [eventProb_compl] at failure
  have small := GDD.Sampling.exp_neg_nat_le_half_pow (b+2)
  rw [one_div_pow] at small
  refine ⟨fun _ h => length A t q margin a b _ h, sub_le_comm.mp (failure.trans ?_)⟩
  refine (add_le_add_left (add_le_add_right small _) _).trans ?_
  rw [pow_add]
  have hb : 0 < (2:ℝ)^b := by positivity
  field_simp
  norm_num

end CVPRelease.ListLaw
