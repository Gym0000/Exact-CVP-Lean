import ExactCVP.ReleaseWeightJoinPlaced

/-! # Uniform bounds from the original instance and a coefficient word bound -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

open GramScale (common array tab)
open Spec (cvpBits)

variable {m l k d r n p y : ℕ} {B : Basis m l} {t : Fin m → ℚ} {xs : List (Coeff (l-k))}
  {Q : ℚ} {P : Program} {s : State}

/-- A bound that works simultaneously for all projection cuts. -/
def projectedWidth (m l L : ℕ) := GramActual.field m l (2*L)

theorem projected_eq (m l L : ℕ) :
    projectedWidth m l L = 2*L + (l+1)*(l+1) + (l+1)*(m+4*L) + 1 := by
  unfold projectedWidth GramActual.field
  rw [← Nat.mul_assoc 2 2]

theorem projection_bounds (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (k : ℕ) :
    let L := (cvpBits B t).length
    let u := projectedWidth m l L
    Edge.FitsTable u (array B t k) ∧ Edge.Fits u (tab B t k).target ∧
      bits (common B t k) ≤ u + L := by
  intro L u
  obtain ⟨mx, vt⟩ := ScoreRAM.cleared_bits B t 0
  simp only [ScoreRAM.wireWidth, max_eq_left (Nat.zero_le _)] at mx vt
  have small : GramRAM.Small (2*L) (GramScale.columns B t) (GramScale.rhs B t) := by
    refine ⟨?_, ?_⟩
    · intro i j
      rw [GramScale.columns, Twice.inputDen_eq]
      exact mx j i
    · intro i
      rw [GramScale.rhs, Twice.inputDen_eq]
      exact vt i
  have fit : GramRAM.ScaleFits u (tab B t k) :=
    GramActual.fits (GramScale.independent B t full) small k
  refine ⟨fun i j => fit.2.1 (Pick.offset k j) i, fit.2.2, ?_⟩
  rw [common, Twice.inputDen_eq]
  exact (LinftySVP.Algorithm.bits_mul_bound ..).trans
    (Nat.add_le_add fit.1 (Twice.denominator_bits B t))

theorem wire_bounds (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (Q : ℚ)
    (rows : ∀ z ∈ xs, Edge.Fits y z) :
    let L := (cvpBits B t).length
    let u := projectedWidth m l L
    Bounds B t k xs Q (max u y) (u+L) (ScalarBounds.ratBits Q) := by
  obtain ⟨mx, vt, den⟩ := projection_bounds full t k
  exact ⟨fun i j => (mx i j).trans (le_max_left ..), fun i => (vt i).trans (le_max_left ..),
    fun i j => (rows (xs.get i) (List.get_mem ..) j).trans (le_max_right ..), den, le_rfl⟩

/-- No projected-field estimates are required at this entry. The coefficient
bound and the original input length are proof parameters only. -/
theorem wire_placed {A : Basis m (15*d+r)} {ys : List (Coeff (15*d+r-k))}
    (full : LinearIndependent ℚ A.col) (hk : k ≤ 15*d+r)
    (pos : 0 < ys.length) (hq : 0 < Q) (high : 258 ≤ p)
    (rows : ∀ z ∈ ys, Edge.Fits y z) (entry : Input p A t k ys Q (precision ys.length n) s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    let L := (cvpBits A t).length
    let u := projectedWidth m (15*d+r) L
    ∃ z j, Execution P s z j p m (15*d+r-k) ys.length (max u y) (u+L) (ScalarBounds.ratBits Q)
      (precision ys.length n) (SeriesResult p A t k ys pos Q n)
        (Input p A t k ys Q (precision ys.length n)) :=
  series_placed full hk pos hq high (wire_bounds full t Q rows) entry live code

#print axioms projectedWidth
#print axioms projected_eq
#print axioms projection_bounds
#print axioms wire_bounds
#print axioms wire_placed
end CVPRelease.WeightJoin
