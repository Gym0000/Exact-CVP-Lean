import ExactCVP.ReleaseSeriesRows
import ExactCVP.ReleaseAuxiliary

/-!
# Correctness of rows in the integer coordinates of the projected matrix

Both the child output and the parent read these same integers. Neither is
parametrized by a choice of orthogonal coordinates in real space.
-/
noncomputable section
namespace CVPRelease.CorrectRows
open CVP CVP.FixedMoves CVP.IntegerAveraging CVP.Parameters CVP.FlagBasis
open CVP.ListCard CVP.ParityMass GDD.Prob CVPBase RationalChart

variable {p m n k d : ℕ}

def Good (A : Spec.Basis p m) (t : Fin p → ℚ) (n : ℕ) (q : ℝ) (xs : List (Vec m)) : Prop :=
  xs.Nodup ∧ ∀ z, z ∈ xs ↔
    ‖-euclideanEmbedding t + point A z‖^2 ≤
      offset (groupOf A) (-euclideanEmbedding t) + (n:ℝ)^3*q^2

theorem enum_iff {X : Type} [AddCommGroup X] (b : Vec m ≃+ X) (xs : List (Vec m))
    (S : Finset X) :
    Suffix.Enumerates (b ∘ xs.get) S ↔ xs.Nodup ∧ ∀ z, z ∈ xs ↔ b z ∈ S := by
  constructor
  · intro h
    have inj : Function.Injective xs.get := fun _ _ e => h.injective (congrArg b e)
    refine ⟨List.nodup_iff_injective_get.mpr inj,?_⟩
    intro z
    rw [h.mem_iff,List.mem_iff_get]
    simp only [Function.comp_apply,b.injective.eq_iff]
  · rintro ⟨nd,mem⟩
    refine ⟨b.injective.comp (List.nodup_iff_injective_get.mp nd),?_⟩
    intro y
    obtain ⟨z,rfl⟩ := b.surjective y
    rw [← mem,List.mem_iff_get]
    simp only [Function.comp_apply,b.injective.eq_iff]

theorem original (A : Spec.Basis p m) (t : Fin p → ℚ) (hA : LinearIndependent ℚ A.col)
    (n : ℕ) (q : ℝ) (xs : List (Vec m)) :
    Suffix.Enumerates ((Front.coordinates hA).symm ∘ xs.get)
      (Projected.A (groupOf A) (-euclideanEmbedding t) q ((n:ℝ)^3)) ↔ Good A t n q xs := by
  rw [enum_iff,Good]
  simp only [Projected.mem_A,Front.coordinates_point]

theorem at_cut (A : Spec.Basis p (15*d+m)) (hk : k ≤ 15*d+m) (t : Fin p → ℚ)
    (hA : LinearIndependent ℚ A.col) [DiscreteTopology (CommonTable.P (columnMap A) k)]
    (xs : List (Vec (15*d+m-k))) (i n : ℕ) (s : ℝ) :
    TableReader.Complete A hk t hA xs n i s ↔
      Good (Projector.image A k) (projectOff A k t) n (Pick.q s n i) xs := by
  rw [TableReader.Complete, enum_iff, Good]
  have im : groupOf (Projector.image A k) = CommonTable.P (columnMap A) k :=
    Projector.image_chart_group A k
  simp only [Projected.mem_A,Projector.point_eq_suffixEquiv A hA hk,
    Projector.embed_target,im]

theorem terminal (A : Spec.Basis p (15*d+m)) (hk : k ≤ 15*d+m) (t : Fin p → ℚ)
    (hA : LinearIndependent ℚ A.col) (stop : k = 15*d+m) (i n : ℕ) (s : ℝ) :
    Good (Projector.image A k) (projectOff A k t) n (Pick.q s n i) [fun _ => 0] := by
  let _ : DiscreteTopology (CommonTable.P (columnMap A) k) := by
    rw [← show groupOf (Projector.image A k) = CommonTable.P (columnMap A) k from
      Projector.image_chart_group A k]
    infer_instance
  exact (at_cut A hk t hA _ i n s).mp (Auxiliary.terminal A t hA hk stop n i s)

end CVPRelease.CorrectRows
