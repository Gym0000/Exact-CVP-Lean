import ExactCVP.ReleaseDrawPack

/-! Exact discrete laws for arbitrary widths. -/

namespace CVPRelease.Draw
open LinftySVP.Algorithm
open scoped ENNReal
noncomputable section

/-- Normalized counting mass, in the same PMF monad as RAM execution. -/
def uniform (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))

theorem uniform_apply {α : Type} [Fintype α] [Nonempty α] (a : α) :
    uniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

theorem uniform_map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (uniform α).map e = uniform β := by
  classical
  apply PMF.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [PMF.map_apply, tsum_eq_single x]
  · simp [uniform_apply, Fintype.card_congr e]
  · intro z hz
    exact ite_eq_right (fun he => hz (e.injective he.symm))

/-- Packing a uniform ordered bit vector gives a uniform scalar. -/
theorem ticket_uniform (N : ℕ) :
    (uniform (Fin N → Bool)).map ticket = uniform (Fin (2 ^ N)) :=
  uniform_map_equiv (ticketEquiv N)

/-- The exact point mass, including mass one when N is zero. -/
theorem ticket_prob {N : ℕ} (t : Fin (2 ^ N)) :
    (uniform (Fin N → Bool)).map ticket t = ((2 : ℝ≥0∞) ^ N)⁻¹ := by
  rw [ticket_uniform, uniform_apply, Fintype.card_fin]
  simp

theorem ticket_bind {N : ℕ} {α : Type*} (k : Fin (2 ^ N) → PMF α) :
    (uniform (Fin N → Bool)).bind (fun x => k (ticket x)) =
      (uniform (Fin (2 ^ N))).bind k := by
  rw [← ticket_uniform, PMF.bind_map]
  rfl

/-- Reindex an exact finite sum, without any measurability or positivity conditions. -/
theorem sum_ticket {N : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin (2 ^ N) → α) :
    (∑ x : Fin N → Bool, f (ticket x)) = ∑ t, f t :=
  Fintype.sum_equiv (ticketEquiv N) _ _ (fun _ => rfl)

/-- One fair RAM bit, followed by independent uniform data. -/
theorem coin_prod_uniform (α : Type) [Fintype α] [Nonempty α] :
    (coin.bind fun b => (uniform α).map (Prod.mk b)) = uniform (Bool × α) := by
  classical
  apply PMF.ext
  rintro ⟨b, a⟩
  rw [PMF.bind_apply, tsum_eq_single b]
  · rw [PMF.map_apply, tsum_eq_single a]
    · have fair : coin b = (2 : ℝ≥0∞)⁻¹ := rfl
      simp [fair, uniform_apply, ENNReal.mul_inv, Fintype.card_ne_zero]
    · intro x hx
      exact ite_eq_right (fun e => hx (Prod.mk.inj e).2.symm)
  · intro c hc
    rw [PMF.map_apply]
    simp [Ne.symm hc]

/-- Ordered draws from the actual RAM coin. This is a probability law used to
state a writer's interface, with no instruction added to the machine. -/
def fairBits : (N : ℕ) → PMF (Fin N → Bool)
  | 0 => PMF.pure (fun _ => false)
  | N + 1 => coin.bind fun b =>
      (fairBits N).map fun x => Fin.cons (α := fun _ => Bool) b x

theorem fairBits_uniform (N : ℕ) : fairBits N = uniform (Fin N → Bool) := by
  induction N with
  | zero =>
    apply PMF.ext
    intro x
    have e : x = fun _ => false := funext fun i => Fin.elim0 i
    simp [fairBits, uniform_apply, e]
  | succ N ih =>
    have h := uniform_map_equiv (Fin.consEquiv (n := N) (fun _ => Bool))
    rw [← coin_prod_uniform, PMF.map_bind] at h
    simp only [PMF.map_comp] at h
    rw [fairBits, ih]
    exact h

theorem fairBits_ticket (N : ℕ) :
    (fairBits N).map ticket = uniform (Fin (2 ^ N)) := by
  rw [fairBits_uniform, ticket_uniform]

end
end CVPRelease.Draw
