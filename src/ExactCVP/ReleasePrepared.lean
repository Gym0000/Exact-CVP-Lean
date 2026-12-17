import ExactCVP.ReleaseGridSolve

/-!
# Success without supplied scales, masses, lists, or a preferred orientation

Correctness concerns the monadic driver on a prepared rational basis.
The only services in the interpretation are the two decoded guest laws
and fresh finite tapes. This file does not charge the host driver.
-/
namespace CVPRelease.Prepared

open CVP CVP.Parameters CVP.FixedMoves CVP.ListCard CVP.IntegerAveraging CVP.ParityMass
open GDD.Prob Compete GridSolve ActualTags ForestInput

variable {p n d : ℕ} {ρ δ : ℝ} (A : Spec.Basis p n) (t : Fin p → ℚ)
    {c : CVP.Parameters.Schedule} {S Z : FasterSVP.RAM.Program} {T : ℕ → ℕ}

noncomputable section

/-- One prefix law. The depth is chosen in the proof only. -/
theorem covered (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ) (ok : Regime.Valid c n)
    (ready : Projector.Ready A n) {q : ℚ} (hq : 0 < q) (present : q ∈ widths A)
    (sched : d = hot c n ∨ d = cold c n)
    (adm : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ))) :
    63/64 ≤ eventProb (moving A RecPlan.fair (NetCall.service S (Rect.cost hs)) c 4)
      {us | Given.net A q us d 4} := by
  let K : NetTape.Service p n := NetCall.service S (Rect.cost hs)
  let μ := ForestInput.join A (fun _ => 0) q RecPlan.fair K c d 0 4
  obtain ⟨g,hg,e⟩ := List.mem_map.mp present
  have eq : q = (g.1:ℚ)/g.2 := e.symm.trans (decode_eq g)
  have law := (marginals A (fun _ => 0) q K c d 0 4).1
  have miss := miss_net A q hs fit ok ready (sched.imp_right Or.inr) hq adm
    ⟨g,hg,eq⟩ μ law
  rw [eventProb_compl, law] at miss
  rw [moving_law]
  exact le_trans (by norm_num) (sub_le_comm.mp miss)

/-- For this particular instance one good event suffices. Other grid
positions run in full, but they cannot spoil an already optimal answer. -/
theorem witness (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ) (ok : Regime.Valid c n)
    (ready : Projector.Ready A n) (calls : Signed.Calls Z T) :
    ∃ D : Set (List (Vec n)),
      63/64 ≤ eventProb (moving A RecPlan.fair (NetCall.service S (Rect.cost hs)) c 4) D ∧
      ∀ us ∈ D, 15/16 ≤ quality A t (walk A t RecPlan.fair c us (search A t c Z T)) := by
  obtain ⟨m,hm⟩ := Discrete.attained (groupOf A) (origin t)
  obtain ⟨i,j,u,v,_,eu,ev,hu,uv,lo,hi,_,_,alt⟩ :=
    grid_transition A t m ready.independent (ok.large fit) hm
  have gu := present A (List.getElem_mem i.isLt) eu
  have gv := present A (List.getElem_mem j.isLt) ev
  rcases alt with coldCase | hotCase
  · refine ⟨_, covered A hs fit ok ready hu gu (.inr rfl) lo, ?_⟩
    exact fun _ net => cold_hit A t fit ok ready hu gu lo coldCase net _
  · refine ⟨_, covered A hs fit ok ready (hu.trans_le uv) gv (.inl rfl) hi, ?_⟩
    exact fun _ net => hot_hit A t fit ok ready hu uv gu gv lo hi net
      (solves A t fit ok ready calls hu lo hm) hotCase

/-- Explicit proof-time interpretation of the finite program. -/
def law (c : CVP.Parameters.Schedule) (S Z : FasterSVP.RAM.Program)
    (U : Cost) (T : ℕ → ℕ) : PMF (Vec n) :=
  program A t RecPlan.fair c (NetCall.service S U) (DenseCoeff.interpret n Z T)

theorem success (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ) (ok : Regime.Valid c n)
    (ready : Projector.Ready A n) (calls : Signed.Calls Z T) :
    945/1024 ≤ eventProb (law A t c S Z (Rect.cost hs) T) {z | Spec.Nearest A t z} := by
  obtain ⟨D,hmass,hcond⟩ := witness A t hs fit ok ready calls
  refine le_trans (by norm_num : (945:ℝ)/1024 ≤ (63/64)*(15/16)) ?_
  exact Given.bind_lower _ (fun us => walk A t RecPlan.fair c us (search A t c Z T)) D
    {z | Spec.Nearest A t z} hmass (by norm_num) (fun us _ => hcond us)

theorem triangle (hs : Spec.ExactSVP S ρ) (hz : Spec.Triangle Z δ) (fit : Fits c ρ δ) :
    ∃ T K, 0 < (K:ℕ) ∧ (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) ∧
      Signed.Calls Z T ∧
      ∀ p n, ∀ B : Spec.Basis p n, ∀ y : Fin p → ℚ, Regime.Valid c n →
        Projector.Ready B n →
        945/1024 ≤ eventProb (law B y c S Z (Rect.cost hs) T) {z | Spec.Nearest B y z} := by
  obtain ⟨τ,K,hK,rate,correct⟩ := Signed.calls_of_triangle Z hz
  exact ⟨τ,K,hK,rate,correct,fun _ _ B y ok ready => success B y hs fit ok ready correct⟩

end
end CVPRelease.Prepared
