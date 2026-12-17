module

public import CVP.ListCard
public import CVP.Sumset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # The original coefficient table as a geometric search input -/

@[expose] public section
noncomputable section
namespace CVP.ListCard
open CVP.FixedMoves CVP.NearTable CVP.MoveGeometry CVP.Candidates CVP.Sumset CVP.Parameters
open CVP.GaussianMass CVP.ParityMass
open scoped Classical

variable {m n d : ℕ} {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {δ : ℚ}
    {xs : List (Fin n → ℤ)}

/-- The residual is the lattice image minus the target. -/
def residuals (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (xs : List (Fin n → ℤ)) :
    Finset (Ambient m) := (xs.map (FixedMoves.residual B t)).toFinset

theorem mem_residuals {y : Ambient m} :
    y ∈ residuals B t xs ↔ ∃ c ∈ xs, FixedMoves.residual B t c = y := by
  rw [residuals,List.mem_toFinset,List.mem_map]

theorem residuals_card (hB : LinearIndependent ℚ B.col)
    (nd : (xs.map NearTable.parity).Nodup) (t : Fin m → ℚ) :
    (residuals B t xs).card = xs.length := by
  rw [residuals,List.toFinset_card_of_nodup
    ((List.Nodup.of_map _ nd).map (residual_injective B t hB)),List.length_map]

theorem residuals_parity (hB : LinearIndependent ℚ B.col)
    (nd : (xs.map NearTable.parity).Nodup) (t : Fin m → ℚ) :
    ParityTable (groupOf B) (origin t) (residuals B t xs) where
  translated y hy := by
    obtain ⟨c,_,rfl⟩ := mem_residuals.mp hy
    rw [← translate,add_sub_cancel_left]
    exact ⟨c,rfl⟩
  separated x hx y hy z hz eq := by
    obtain ⟨c,hc,rfl⟩ := mem_residuals.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_residuals.mp hy
    obtain ⟨u,rfl⟩ := (show z ∈ lattice B from hz)
    have same : b = move c u := by
      apply residual_injective B t hB
      rw [residual_move,two_smul,← two_nsmul,← eq]
      abel
    have he : c = b := by
      refine List.inj_on_of_nodup_map nd hc hb ?_
      rw [same]
      funext i
      simp only [NearTable.parity,move]
      omega
    rw [he]

theorem residuals_near
    (inside : ∀ z, Near B t δ z → Cell (lattice B) (3/2) (residual B t z) → z ∈ xs)
    (outside : ∀ z ∈ xs, Near B t δ z) :
    ContainsNear (groupOf B) (origin t) δ (residuals B t xs) where
  inside k cell short := by
    obtain ⟨z,hz⟩ := (show (k:Ambient m) ∈ lattice B from k.property)
    rw [← hz,translate] at short cell ⊢
    refine mem_residuals.mpr ⟨z,inside z ?_ cell,rfl⟩
    intro y
    have h := offset_le (groupOf B) (origin t) ⟨point B y,⟨y,rfl⟩⟩
    change offset _ _ ≤ ‖origin t + point B y‖^2 at h
    rw [translate] at h
    have b := short.trans (add_le_add_left h (δ:ℝ))
    rw [norm_residual_sq,norm_residual_sq] at b
    exact_mod_cast b
  outside y hy := by
    obtain ⟨z,hz,rfl⟩ := mem_residuals.mp hy
    exact near_offset (L := groupOf B) rfl (outside z hz)

/-- All postconditions needed by the two-list search hold for the same
corrected, deduplicated table of original coefficients. -/
theorem search_input {b : ℝ}
    (hB : LinearIndependent ℚ B.col) {q : ℚ} (hq : 0 < q)
    {us roots : List (Fin n → ℤ)}
    (net : NetDepth.Covered B d q us)
    (hits : ∀ z, Near B t δ z → Cell (lattice B) (3/2) (residual B t z) →
      ∃ u, z + 2 • u ∈ roots ∧ NetMass.Q (Real.sqrt (q:ℝ)) (point B u) ≤ 19*d/3)
    (hδ : 0 ≤ δ) (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (hg : logRatio (groupOf B) (Real.sqrt (q:ℝ)) ≤ 17*d)
    (hp : ratio (groupOf B) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^b) :
    let S := output B t us roots (NetDepth.steps B d q + 1) δ
    let U := residuals B t S
    U.card = S.length ∧ U.card ≤ 2^(⌈b⌉₊+18*d) ∧ U.Nonempty ∧
      ParityTable (groupOf B) (origin t) U ∧ ContainsNear (groupOf B) (origin t) δ U ∧
      ∀ y ∈ U, Cell (lattice B) 3 y := by
  intro S U
  obtain ⟨bound,nd,⟨z,hz,_⟩,lo,hi⟩ := list_guarantee hB hq net hits hδ tol hg hp
  have card : U.card = S.length := residuals_card hB nd t
  refine ⟨card,card.le.trans bound,⟨_, mem_residuals.mpr ⟨z,hz,rfl⟩⟩,
    residuals_parity hB nd t, residuals_near lo (fun y hy => (hi y hy).1),?_⟩
  intro y hy
  obtain ⟨c,hc,rfl⟩ := mem_residuals.mp hy
  exact (hi c hc).2

end CVP.ListCard
