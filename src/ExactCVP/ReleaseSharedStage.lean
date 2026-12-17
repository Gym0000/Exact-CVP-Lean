import ExactCVP.ReleaseAccuracyFinite
import ExactCVP.ReleaseCold
import ExactCVP.ReleaseCover

/-!
# Keeping the child table when building the next table

A history may include every prior row and all movement samples. The fresh
experiment gets one reader chosen from that history. Its tape length may
depend on the actual history. The conclusion bounds failure of the joint
history, so a later consumer can reuse both tables together.
-/
noncomputable section
namespace CVPRelease.SharedStage
open CVP CVP.Parameters CVP.IntegerAveraging CVP.BinaryFiber GDD.Prob

variable {Θ X : Type} (env : PMF Θ) (bad : Set Θ)

theorem retain (K : Θ → PMF X) (wrong : Θ → Set X) {ε : ℝ} (he : 0 ≤ ε)
    (step : ∀ θ ∈ env.support, θ ∉ bad → eventProb (K θ) (wrong θ) ≤ ε) :
    eventProb (Cold.extend env K) {p | p.1 ∈ bad ∨ p.2 ∈ wrong p.1} ≤
      eventProb env bad + ε := by
  apply Lists.charge_bad env _ bad _ he
  intro θ hθ ok
  rw [eventProb_map]
  have eq : Prod.mk θ ⁻¹' {p : Θ × X | p.1 ∈ bad ∨ p.2 ∈ wrong p.1} = wrong θ := by
    ext x
    simp [ok]
  rw [eq]
  exact step θ hθ ok

variable {m n n₀ N j : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : AddSubgroup E} [DiscreteTopology L]
    (e : L ≃+ ((Fin (15*0) ⊕ Fin m) → ℤ)) (M : Maps (15*0) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*0) ⊕ Fin m)
    {s' q Q : ℝ} (t : E) [NeZero N]

/-- A single unconditional charge for the old bad event, with the whole
per-leaf error and the full number of parent repetitions. -/
theorem project {B : Θ → ℕ} (sample : ∀ θ, Front.Bits (B θ) → Vec n)
    (hj : 3 ≤ j) (hN : N = 4^(j+1)) (hw : (2*(j+1)+1)*(j+1)+4 ≤ padding n₀)
    (hq : 0 < q) (hQ : 2*(n₀:ℝ) ≤ Q) (hscale : Q^2*q ≤ s')
    (light : 2*N*RankGap.mass (L : Set E) s' ≤ (2:ℝ)^padding n₀)
    (hr : n ≤ n₀) (k : ℕ)
    (reader : ∀ θ ∈ env.support, θ ∉ bad →
      tvDist (TreeHit.leaf (d:=0) e M b t
        (Cover.width_pos hq (by have := Accuracy.scheduled_rank hj hw; omega) hQ hscale) (j+1))
        ((Poisson.uniform (Front.Bits (B θ))).map (sample θ)) ≤ Accuracy.error n₀) :
    let K := fun θ => Cover.tableLaw e M b order t q n₀ N j (padding n₀)
      (sample θ) (Cover.repetitions n (padding n₀) k)
    eventProb (Cold.extend env K)
      {p | p.1 ∈ bad ∨ p.2 ≠ Projected.A L (-t) q ((n₀:ℝ)^3)} ≤
        eventProb env bad + 1/(2:ℝ)^k := by
  intro K
  have hn₀ : 4 ≤ n₀ := by have := Accuracy.scheduled_rank hj hw; omega
  refine retain env bad K (fun _ => {T | T ≠ Projected.A L (-t) q ((n₀:ℝ)^3)})
    (by positivity) ?_
  intro θ hθ ok
  have prec := (mul_le_mul_of_nonneg_left (reader θ hθ ok)
    (Nat.cast_nonneg (α:=ℝ) (Front.arrivals n 0 (padding n₀)))).trans (Accuracy.finite hn₀ hr 0)
  rw [show Front.arrivals n 0 (padding n₀) = (2:ℕ)^(n+4*padding n₀) by rw [Front.arrivals, Nat.sub_zero]; rfl] at prec
  have hit := Cover.success e M b order t (sample θ) hj hN hw hq hn₀ hQ hscale light
    prec k
  change eventProb (K θ) ({Projected.A L (-t) q ((n₀:ℝ)^3)} : Set (Finset L))ᶜ ≤ _
  rw [eventProb_compl]
  exact sub_le_comm.mp hit

end CVPRelease.SharedStage
