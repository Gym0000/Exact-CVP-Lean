import ExactCVP.ReleaseRectSetupCode

/-! # The real tagged input and the lower bound on later array bases

The raw input buffer must already have been consumed or relocated when
low registers and the seven header words are reused. The clean tail
itself is available directly from the public loader.
-/
namespace CVPRelease.RectSetup

open CVP.Parameters
open LinftySVP.Algorithm (loadBits loadBits_header loadBits_support_subset init Memory)
open Spec (Basis cvpBits)

variable {n d : ℕ} {plan : Schedule} {ρ δ : ℝ}

/-- The first unused address is one past the last tagged bit. -/
theorem wire_high (A : Basis d n) (t : Fin d → ℚ) (hd : n ≤ d) (hn : 7 ≤ n) :
    265 ≤ (cvpBits A t).length + 1 := by
  have large := Wire.cvpBits_length_lower A t
  have prod : 7*7 ≤ d*n := Nat.mul_le_mul (hn.trans hd) hn
  omega

theorem initial_high (A : Basis d n) (t : Fin d → ℚ)
    (ind : LinearIndependent ℚ A.col) (main : Large plan n) :
    265 ≤ (cvpBits A t).length + 1 := by
  have hd : n ≤ d := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using ind.fintype_card_le_finrank
  have := main.block_pos
  unfold block at this
  exact wire_high A t hd (by omega)

theorem initial_layout (A : Basis d n) (t : Fin d → ℚ)
    (ind : LinearIndependent ℚ A.col) (fit : Fits plan ρ δ) (main : cutoff plan ≤ n) :
    let m := (init (loadBits (cvpBits A t))).mem
    let F := (m 0).toNat + 1
    F = (cvpBits A t).length + 1 ∧ 265 ≤ F ∧ Guest.Clean F m ∧
      ∀ i ≥ F, 265 ≤ i := by
  have hi := initial_high A t ind (fit.large main)
  change let m := loadBits (cvpBits A t)
         let F := (m 0).toNat + 1
         F = _ ∧ 265 ≤ F ∧ Guest.Clean F m ∧ ∀ i ≥ F, 265 ≤ i
  dsimp only
  rw [loadBits_header, Int.toNat_natCast]
  refine ⟨rfl, hi, ?_, fun _ le => hi.trans le⟩
  intro i le
  by_contra nz
  have lt := Finset.mem_range.mp (loadBits_support_subset (cvpBits A t)
    (Finsupp.mem_support_iff.mpr nz))
  omega

#print axioms initial_high
#print axioms initial_layout

end CVPRelease.RectSetup
