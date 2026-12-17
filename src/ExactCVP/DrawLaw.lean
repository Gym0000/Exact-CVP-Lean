import ExactCVP.Base
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

open scoped ENNReal

/-- The finite uniform law as a PMF, with no choice of enumeration. -/
noncomputable def drawUniform (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))

theorem drawUniform_apply {α : Type} [Fintype α] [Nonempty α] (x : α) :
    drawUniform α x = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

theorem drawUniform_mem {α : Type} [Fintype α] [Nonempty α] (x : α) :
    x ∈ (drawUniform α).support := by
  rw [PMF.mem_support_iff, drawUniform_apply]
  simp

/-- Splitting a uniform source by a bijection gives two independent uniform inputs. -/
theorem drawUniform_split {A B C D : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] (e : A × B ≃ C) (f : C → D) :
    (drawUniform C).map f =
      (drawUniform A).bind fun a => (drawUniform B).map fun b => f (e (a, b)) := by
  apply PMF.ext
  intro d
  simp only [PMF.map_apply, PMF.bind_apply, tsum_fintype, drawUniform_apply]
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.card_congr e.symm, Fintype.card_prod,
    Nat.cast_mul, ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  simp only [Finset.mul_sum, mul_ite, mul_zero]

theorem drawUniform_bool : drawUniform Bool = coin := by
  apply PMF.ext
  intro b
  simp [drawUniform_apply, coin, FasterSVP.RAM.coin]

theorem drawUniform_bits {L : ℕ} (v : Fin L → Bool) :
    drawUniform (Fin L → Bool) v = ((2 : ℝ≥0∞)^L)⁻¹ := by
  simp [drawUniform_apply]

theorem drawUniform_cons {L : ℕ} {D : Type} (f : (Fin (L+1) → Bool) → D) :
    (drawUniform (Fin (L+1) → Bool)).map f =
      coin.bind fun b => (drawUniform (Fin L → Bool)).map fun t => f (Fin.cons b t) := by
  rw [← drawUniform_bool]
  exact drawUniform_split (Fin.consEquiv (fun _ : Fin (L+1) => Bool)) f

end Pilot.B
