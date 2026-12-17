import ExactCVP.ReleaseTiny
import ExactCVP.ReleaseLists
import ExactCVP.ReleaseTableRows
import ExactCVP.ReleaseSquareQuery
import ExactCVP.ReleaseCleanListIds
import ExactCVP.ReleaseCleanListChoice

/-!
# Executable correction, parity selection and CVP output

`program_eq` is an unconditional equality of lists. The stream may be
empty, have duplicate rows, or fail every geometric hypothesis. Pass
counts and tie rules are proved separately. The reference association
list may search its accumulated entries for each row. We make no RAM
time or space claim.

`programByIds` is the equivalent sort-and-scan implementation. It sorts
occurrence IDs by parity, reduces stable slices in one pass, then sorts
the (last ID, winner ID) pairs by last ID. See `selectIds_spec` for the
per-occurrence guarantee and `ordered_scan_eq` for the sorting interface.

`good_of_correct` consumes the deterministic root guarantee. The final
selector `choose` and its tagged encoding `reply` also accept lists
produced independently of this construction.
-/

namespace CVPRelease.CleanList

open Spec CVP CVP.ListCard CVP.ParityMass

variable {p n : ℕ} (A : Basis p n) (t : Fin p → ℚ)

/-- Attach IDs after correction. Only the winning coefficients are emitted. -/
def representatives (xs : List (Coeff n)) : List (Coeff n) :=
  (buckets A t xs.zipIdx).map fun s => s.winner.1

theorem representatives_eq (xs : List (Coeff n)) :
    representatives A t xs = NearTable.representatives A t xs :=
  buckets_rows A t xs

/-- Correct with a fresh cap per row, take one winner per parity in last
occurrence order, trim, then enforce the public size bound. -/
def program (q margin : ℚ) (d a : ℕ) (us xs : List (Coeff n)) : List (Coeff n) :=
  let ys := survivors A t us xs (cap A d q)
  checked a d (trim A t margin (representatives A t ys))

/-- Exact list equality for all inputs, including failure paths. -/
theorem program_eq (q margin : ℚ) (d a : ℕ) (us xs : List (Coeff n)) :
    program A t q margin d a us xs = Lists.finish A t q margin d a us xs := by
  rw [program, checked_eq, trim_eq, representatives_eq, survivors_eq, cap_eq]
  rfl

/-- The same pipeline with a stable ID sort and a contiguous bucket scan. -/
def programByIds (q margin : ℚ) (d a : ℕ) (us xs : List (Coeff n)) : List (Coeff n) :=
  let ys := survivors A t us xs (cap A d q)
  checked a d (trim A t margin (gather A t ys))

theorem programByIds_eq (q margin : ℚ) (d a : ℕ) (us xs : List (Coeff n)) :
    programByIds A t q margin d a us xs = program A t q margin d a us xs := by
  rw [programByIds, program, gather_eq, representatives_eq]

theorem program_length (q margin : ℚ) (d a : ℕ) (us xs : List (Coeff n)) :
    (program A t q margin d a us xs).length ≤ Lists.budget a d := by
  rw [program_eq]
  exact Lists.finish_length A t q margin d a us xs

theorem program_parity (q margin : ℚ) (d a : ℕ) (us xs : List (Coeff n)) :
    ((program A t q margin d a us xs).map NearTable.parity).Nodup := by
  let ys := survivors A t us xs (cap A d q)
  have h : (trim A t margin (representatives A t ys)).Sublist
      (NearTable.representatives A t ys) := by
    rw [representatives_eq, trim]
    split
    · exact List.nil_sublist _
    · exact List.filter_sublist
  rw [program, checked]
  split
  · exact (NearTable.distinct A t ys).sublist (h.map _)
  · exact List.nodup_nil

theorem program_negative (q : ℚ) {margin : ℚ} (hm : margin < 0) (d a : ℕ)
    (us xs : List (Coeff n)) : program A t q margin d a us xs = [] := by
  rw [program, trim_negative A t hm]
  simp [checked]

variable {q margin : ℚ} {d a : ℕ} {us xs : List (Coeff n)}

/-- If the root guarantee is already available, its consequences for the
particular covered move table suffice. No width or mass premise is needed. -/
theorem good_of_correct (hA : LinearIndependent ℚ A.col)
    (net : NetDepth.Covered A d q us) (ok : Front.Correct A t q margin d a xs) :
    Lists.Good A t margin d a (program A t q margin d a us xs) := by
  obtain ⟨len, nd, ⟨z, hz, near⟩, inside, outside⟩ := ok us net
  rw [program_eq, Lists.finish, Lists.checked, Lists.budget, ite_eq_left len]
  refine ⟨len, residuals_card hA nd t, ⟨_, mem_residuals.mpr ⟨z, hz, rfl⟩⟩,
    residuals_parity hA nd t, residuals_near inside (fun y hy => (outside y hy).1),
    ?_, z, hz, near⟩
  intro y hy
  obtain ⟨c, hc, rfl⟩ := mem_residuals.mp hy
  exact (outside c hc).2

/-- Derive the root guarantee from readiness and the upper width and mass bounds. -/
theorem program_good (hA : LinearIndependent ℚ A.col) (hq : 0 < q) (hm : 0 ≤ margin)
    (tol : (Real.pi / Real.log 2) * (margin : ℝ) ≤ d * (q : ℝ))
    (upper : GaussianMass.logRatio (groupOf A) (Real.sqrt (q : ℝ)) ≤ 17 * (d : ℝ))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q : ℝ)) ≤ (2 : ℝ)^a)
    (net : NetDepth.Covered A d q us) (ready : Front.Ready A t q margin d xs) :
    Lists.Good A t margin d a (program A t q margin d a us xs) :=
  good_of_correct A t hA net (ready.correct hA hq hm tol upper mass)

/-- The final coefficient after both stages, with a total zero fallback. -/
def solve (q margin : ℚ) (d a : ℕ) (us xs : List (Coeff n)) : Coeff n :=
  choose A t (program A t q margin d a us xs)

theorem solve_correct (hA : LinearIndependent ℚ A.col)
    (net : NetDepth.Covered A d q us) (ok : Front.Correct A t q margin d a xs) :
    solve A t q margin d a us xs ∈ program A t q margin d a us xs ∧
      Nearest A t (solve A t q margin d a us xs) :=
  choose_good A t (good_of_correct A t hA net ok)

#print axioms representatives
#print axioms program
#print axioms programByIds
#print axioms choose
#print axioms reply
#print axioms solve
#print axioms representatives_eq
#print axioms program_eq
#print axioms programByIds_eq
#print axioms program_length
#print axioms program_parity
#print axioms program_negative
#print axioms good_of_correct
#print axioms program_good
#print axioms solve_correct

end CVPRelease.CleanList
