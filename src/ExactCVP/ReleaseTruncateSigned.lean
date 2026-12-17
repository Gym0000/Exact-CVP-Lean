import ExactCVP.ReleaseTruncateTiles

/-!
# A conditional dense search with real nearest-point answers

The selected kernel samples signed transcripts and compares the returned
points by their squared norms. The bound on elapsed time is for the original
solver states in the transcripts. Fixed and pair fees are explicit charges.
No claim about the implementation cost of the host is implicit here.
-/

namespace CVPRelease.Truncate

open CVP CVP.Recombination CVP.SameCode CVP.Sumset Finset
open LinftySVP.Algorithm
open scoped Classical

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One integer per directed edge, with the diagonal term charged to its source. -/
def scaledEdge (scale : ℝ) (x y : E) : ℤ :=
  ⌊scale * (‖x‖ ^ 2 + 2 * inner ℝ x y)⌋

/-- It is sufficient to clear denominators on the three individual edges.
The norm of the sum need never be evaluated in building an edge table. -/
theorem scaledEdge_sum {scale : ℝ} (x y z : E)
    (xy : ∃ a : ℤ, scale * (‖x‖ ^ 2 + 2 * inner ℝ x y) = a)
    (yz : ∃ b : ℤ, scale * (‖y‖ ^ 2 + 2 * inner ℝ y z) = b)
    (zx : ∃ c : ℤ, scale * (‖z‖ ^ 2 + 2 * inner ℝ z x) = c) :
    ((scaledEdge scale x y + scaledEdge scale y z + scaledEdge scale z x : ℤ) : ℝ) =
      scale * ‖x + y + z‖ ^ 2 := by
  obtain ⟨a, ha⟩ := xy
  obtain ⟨b, hb⟩ := yz
  obtain ⟨c, hc⟩ := zx
  simp only [scaledEdge, ha, hb, hc, Int.floor_intCast, Int.cast_add]
  rw [← ha, ← hb, ← hc, norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_comm x z]
  ring

variable [DecidableEq E] {L : AddSubgroup E} {U V : Finset E} {u v p y : E}
  {k n N : ℕ} {D a scale : ℝ} {Z₀ : Program} {T : ℕ → ℕ}

/-- A sufficient arithmetic hypothesis on actual coordinate pairs only. -/
theorem exactEdges_of_integral
    (clearDenom : ∀ i ∈ labels L U, ∀ w ∈ W L U i, ∀ z ∈ Z L U i, ∀ y ∈ V,
      (∃ a : ℤ, scale * (‖w‖ ^ 2 + 2 * inner ℝ w z) = a) ∧
      (∃ b : ℤ, scale * (‖z‖ ^ 2 + 2 * inner ℝ z y) = b) ∧
      (∃ c : ℤ, scale * (‖y‖ ^ 2 + 2 * inner ℝ y w) = c)) :
    ExactEdges L U V (scaledEdge scale) scale := by
  intro i hi w hw z hz y hy
  obtain ⟨a, b, c⟩ := clearDenom i hi w hw z hz y hy
  exact scaledEdge_sum w z y a b c

/-- The mathematical comparison on the returned points. -/
def normLE {t : E} (x y : Candidate L t) : Bool := decide (‖x.val‖ ^ 2 ≤ ‖y.val‖ ^ 2)

/-- The kernel has no argument specifying the optimal point or its block. -/
def selectedKernel (Z₀ : Program) (T : ℕ → ℕ) (hN : 0 < N)
    (hu : ParityTable L u U) (hv : ParityTable L v V) (hV : V.Nonempty)
    (edge : E → E → ℤ) (coord : L ≃+ (Fin n → ℤ)) (φ : Draw k n) :
    PMF (Report (Candidate L (u + v))) :=
  sweep Z₀ T hN normLE (selectedTasks hu hv hV edge N coord φ)

variable (hN : 0 < N) (hu : ParityTable L u U) (hv : ParityTable L v V)
    (hV : V.Nonempty) (edge : E → E → ℤ) (coord : L ≃+ (Fin n → ℤ))

/-- The conditional two-thirds premise discharged from the signed transcript
law and one optimum in the covered rectangle. -/
theorem selectedKernel_hit (calls : Signed.Calls Z₀ T) (e : Endpoints L U V D a)
    (hp : p ∈ U) (hy : y ∈ V) (best : ‖p + y‖ ^ 2 ≤ D)
    (pos : 0 < scale) (exactEdges : ExactEdges L U V edge scale)
    (φ : Draw k n) (cover : covers coord U p φ) :
    2 / 3 ≤ ((selectedKernel Z₀ T hN hu hv hV edge coord φ).toOuterMeasure
      (Report.answer ⁻¹' answered (nearest L (u + v)))).toReal := by
  refine sweep_hit hN calls (score := fun x : Candidate L (u + v) => ‖x.val‖ ^ 2)
    (fun _ _ => decide_eq_true_iff) ?_ _
    (selected_optimal hu hv hV edge hN coord φ cover e hp hy best pos exactEdges)
  exact fun _ _ le hy z => le.trans (hy z)

/-- Realized time of all the sampled states is charged once per rounded triple. -/
theorem selectedKernel_time (calls : Signed.Calls Z₀ T) (φ : Draw k n) {blockFee : ℕ}
    (fee : ∀ j ∈ selectedTasks hu hv hV edge N coord φ, j.fee T ≤ blockFee)
    (r : Report (Candidate L (u + v))) (hr : r ∈ (selectedKernel Z₀ T hN hu hv hV edge coord φ).support) :
    r.time ≤ blockFee * (∑ i ∈ selected L coord U φ, triples L U N #V i) := by
  let jobs := selectedTasks hu hv hV edge N coord φ
  have pay := List.sum_le_length_nsmul (jobs.map (Task.fee T)) blockFee (by
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
    exact fee j hj)
  rw [List.length_map, smul_eq_mul, Nat.mul_comm, selectedTasks_length] at pay
  exact (sweep_time hN calls jobs r hr).trans pay

/-- Fixed and matched-pair charges plus the actual elapsed times, before
applying the deterministic upper bound for the block calls. -/
def chargedWork (coord : L ≃+ (Fin n → ℤ)) (u : E) (U : Finset E)
    (fixed pairFee : ℕ) (φ : Draw k n) (elapsed : ℕ) : ℕ :=
  fixed + pairFee * pairCount coord u U φ + elapsed

/-- With any valid accounting, the projected answer law and the full
retained records share the same bound. -/
theorem selected_cut (calls : Signed.Calls Z₀ T) (e : Endpoints L U V D a)
    (hp : p ∈ U) (hy : y ∈ V) (best : ‖p + y‖ ^ 2 ≤ D)
    (pos : 0 < scale) (exactEdges : ExactEdges L U V edge scale)
    {B fixed pairFee blockFee : ℕ}
    (fees : ∀ (φ : Draw k n), ∀ j ∈ selectedTasks hu hv hV edge (2^Parameters.block n) coord φ,
      j.fee T ≤ blockFee)
    (account : Accounting (Ω := Draw k n) B
      (drawPrice coord u U V fixed pairFee blockFee) (covers coord U p)) :
    let cost := drawPrice (k := k) coord u U V fixed pairFee blockFee
    let attempt := selectedKernel (k := k) Z₀ T (Nat.two_pow_pos (Parameters.block n))
      hu hv hV edge coord
    7 / 24 ≤ ((answerLaw B cost attempt (fun _ => Report.answer)).toOuterMeasure
        (answered (nearest L (u + v)))).toReal ∧
      ∀ φ r, some (φ, r) ∈ (cut B cost attempt).support →
        chargedWork coord u U fixed pairFee φ r.time ≤ 16 * B := by
  intro cost attempt
  refine ⟨account.answers attempt (fun _ => Report.answer) _ ?_, ?_⟩
  · exact selectedKernel_hit _ hu hv hV edge coord calls e hp hy best pos exactEdges
  · refine retained_bound B cost attempt (fun φ r => chargedWork coord u U fixed pairFee φ r.time) ?_
    intro φ r hr
    exact Nat.add_le_add_left
      (selectedKernel_time _ hu hv hV edge coord calls φ (fees φ) r hr) _

end

#print axioms scaledEdge
#print axioms scaledEdge_sum
#print axioms exactEdges_of_integral
#print axioms normLE
#print axioms selectedKernel
#print axioms selectedKernel_hit
#print axioms selectedKernel_time
#print axioms chargedWork
#print axioms selected_cut

end CVPRelease.Truncate
