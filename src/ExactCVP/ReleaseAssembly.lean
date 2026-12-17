import ExactCVP.ReleaseParameters
import ReleaseSpec
import ExactCVP.ReleaseFlow

/-!
# Public acceptance from a physical distribution of terminal returns

The compiler is an input to these assembly lemmas. The site proving the
remaining implementation premise must handle all valid inputs, small ranks,
bad samples, and every timeout. The lemmas do not construct the algorithm.
-/
noncomputable section
namespace CVPRelease.Assembly
open CVP.Parameters CVPRelease.Flow
open LinftySVP.Algorithm (execute init loadBits WellFormedBuffer)
open scoped ENNReal
abbrev Machine := FasterSVP.RAM.Program

def writeback {n : ℕ} : Option (Spec.Coeff n) → List Bool
  | none => [false]
  | some z => Spec.answer z

variable {m n : ℕ} {P : Machine} {B : Spec.Basis m n} {t : Fin m → ℚ} {b : ℕ}

/-- A physical execution from unmodified public input, with variable
duration. No success restriction is permitted in the universal fields. -/
structure Terminal (P : Machine) (B : Spec.Basis m n) (t : Fin m → ℚ) (b : ℕ)
    (μ : PMF (Exit (Option (Spec.Coeff n)))) : Prop where
  run : Segment P (init (loadBits (Spec.cvpBits B t))) (b+1) μ
  allPaths : ∀ y ∈ μ.support, y.state.halted = true ∧ y.state.time ≤ b ∧
    Spec.Stores y.state.mem (writeback y.value)
  nearest : (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | ∃ z, y.value = some z ∧ Spec.Nearest B t z}

theorem Terminal.law {μ} (h : Terminal P B t b μ) {N : ℕ} (bound : b+1 ≤ N) :
    execute P (Spec.cvpBits B t) N = μ.map Exit.state := by
  refine (h.run.resume N bound).trans ?_
  rw [PMF.map]
  exact bind_on fun y hy => LinftySVP.Algorithm.run_halted P _ _ (h.allPaths y hy).1

theorem Terminal.charged {μ} (h : Terminal P B t b μ) :
    Spec.Trial P (Spec.cvpBits B t) (3*((Spec.cvpBits B t).length+1)^2 + (b+b))
      (Spec.CVPOutput n) (fun u => ∃ z, Spec.Stores u (Spec.answer z) ∧ Spec.Nearest B t z) := by
  let x := Spec.cvpBits B t
  let T := 3*(x.length+1)^2+(b+b)
  have fuel : b+1 ≤ T+1 := by unfold T; omega
  have law := h.law fuel
  constructor
  · intro u hu
    have sp := LinftySVP.Algorithm.peak_le_input_plus_twice_time P (T+1) (loadBits x) u hu
    have initial := LinftySVP.Algorithm.space_loadBits_le x
    rw [law] at hu
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨halt, time, out⟩ := h.allPaths y hy
    refine ⟨halt, time.trans (show b ≤ T by omega), ?_, ?_⟩
    · change y.state.peak ≤ T
      unfold T
      omega
    · cases eq : y.value with
      | none => exact Or.inl (by simpa only [eq,writeback] using out)
      | some z => exact Or.inr ⟨z,by simpa only [eq,writeback] using out⟩
  · rw [law, PMF.toOuterMeasure_map_apply]
    apply h.nearest.trans
    apply μ.toOuterMeasure_mono
    rintro y ⟨⟨z,e,best⟩,hy⟩
    have out := (h.allPaths y hy).2.2
    exact ⟨z,by simpa only [e,writeback] using out,best⟩

/-- Stage boundary. The three overhead functions are subexponential
with a uniform polynomial in input length. There is one physical program
for both branches, fixed before seeing the matrix or the target. -/
def Funded (P : Machine) (c : CVP.Parameters.Schedule) : Prop :=
  ∃ g r u : Cost, HasRate g 0 ∧ HasRate r 0 ∧ HasRate u 0 ∧
    ∀ (m n : ℕ) (B : Spec.Basis m n) (t : Fin m → ℚ), LinearIndependent ℚ B.col →
    ∃ μ, Terminal P B t (totalCost c g r u n (Spec.cvpBits B t).length) μ

theorem close {c : CVP.Parameters.Schedule} {ρ δ : ℝ} (hc : Fits c ρ δ)
    (h : Funded P c) : Spec.ExactCVP P (1-alpha c) := by
  obtain ⟨g,r,u,hg,hr,hu,run⟩ := h
  refine ⟨withSpace (totalCost c g r u),
    (hc.cost_rate hg hr hu).space (sub_nonneg.mpr hc.alpha_lt_one.le), ?_⟩
  intro m n B t hi
  obtain ⟨μ,term⟩ := run m n B t hi
  exact term.charged

/-- The explicit saving follows from a funded terminal implementation.
Its rate witnesses may depend on the solvers, but its schedule does not. -/
theorem quantitative (make : Spec.Builder)
    (work : ∀ (ρ δ : ℝ) (c : CVP.Parameters.Schedule), Fits c ρ δ →
      ∀ S Z, Spec.ExactSVP S ρ → Spec.Triangle Z δ → Funded (make c S Z) c) :
    Spec.Reduction make ∧
    ∀ ρ δ : ℝ, ρ < 1 → 0 < δ → ∃ c : CVP.Parameters.Schedule,
      Fits c ρ δ ∧ min 1 (min (1-ρ) δ) / 2000000000000000 ≤ alpha c ∧
      ∀ S Z, Spec.ExactSVP S ρ → Spec.Triangle Z δ → Spec.ExactCVP (make c S Z) (1-alpha c) := by
  constructor
  · intro ρ δ hr hd
    obtain ⟨c,hc⟩ := exists_schedule hr hd
    exact ⟨c, 1-alpha c, hc, sub_lt_self _ hc.margins.saving,
      fun S Z s z => close hc (work ρ δ c hc S Z s z)⟩
  · intro ρ δ hr hd
    have hc := CVPRelease.Schedule.scaled_fits hr hd
    exact ⟨_,hc,(CVPRelease.Schedule.linear_gap hr hd).2,
      fun S Z s z => close hc (work ρ δ _ hc S Z s z)⟩

end CVPRelease.Assembly
