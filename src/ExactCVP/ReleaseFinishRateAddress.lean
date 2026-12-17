import ExactCVP.ReleaseListReturn

/-!
# Additive address growth of the returning list program

The dictionaries occupy three intervals of length 2^n even on an empty
return. The physical *increment* is independent of every incoming address.
-/

namespace CVPRelease.FinishRate

open CorrSpace (Plan)
open Spec (Basis Coeff)

variable {m n R K u a d : ℕ} {p : Plan} {A : Basis m n} {t : Fin m → ℚ}
  {us raw : List (Coeff n)} {b q : ℤ}

theorem size_add (x y : ℕ) : (x+y).size ≤ max x.size y.size + 1 := by
  have hx : x < 2 ^ max x.size y.size := Nat.size_le.mp (le_max_left ..)
  have hy : y < 2 ^ max x.size y.size := Nat.size_le.mp (le_max_right ..)
  rw [Nat.size_le, pow_succ]
  omega

theorem size_mul (x y : ℕ) : (x*y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem size_self (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

/-- All reservations up to and including the relocated moves. -/
def correctionCells (m n R K : ℕ) :=
  R*n + (K+1) + 10 + (K+1)*n + n + m*n + m + n + K*n

/-- Total increment for exactly u survivors, before trimming. -/
def cells (m n R K u : ℕ) :=
  correctionCells m n R K + 5*u + 3*Nat.pow 2 n + 2*(u*n)

theorem stop_eq (p : Plan) (m n R K : ℕ) :
    p.stop m n K R = p.free + correctionCells m n R K := by
  simp only [Plan.stop, Plan.table, Plan.gap, Plan.y, Plan.x, Plan.current,
    Plan.base, correctionCells, Nat.add_assoc]

theorem nextFree_eq (p : Plan) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d : ℕ) (b q : ℤ) (u : ℕ) :
    CleanSetup.nextFree (ListReturn.layout p A t us raw a d b q) u n =
      p.free + cells m n raw.length us.length u := by
  simp only [CleanSetup.nextFree_eq, ListReturn.layout, stop_eq, cells, Nat.pow_eq, Nat.add_assoc]

theorem cells_mono {m' n' R' K' u' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hr : R ≤ R') (hk : K ≤ K')
    (hu : u ≤ u') :
    cells m n R K u ≤ cells m' n' R' K' u' := by
  unfold cells correctionCells
  simp only [Nat.pow_eq]
  gcongr

/-- Only binary lengths of the two list counts enter this affine bound. -/
def cellBits (m n r k : ℕ) := 3*m + 8*n + 2*r + 3*k + 29

theorem cells_size (m n R K : ℕ) {u : ℕ} (h : u ≤ R) :
    (cells m n R K u).size ≤ cellBits m n R.size K.size := by
  let z : Plan := ⟨0,0,0,0,0,0⟩
  let D : CleanSetup.Descriptor := ⟨0,0,0,z.stop m n K R,0,0,0,0,0⟩
  have first := (Nat.size_le_size (le_max_left _ _)).trans (CorrSpace.address_le z m n K R 0)
  have last := CleanSetup.endpoint_bits D u m n
  have eq : CleanSetup.nextFree D u n = cells m n R K u := by
    simp only [CleanSetup.nextFree_eq, D, stop_eq, z, Nat.zero_add, cells, Nat.pow_eq]
  rw [eq] at last
  change _ ≤ (z.stop m n K R).size + _ + _ + _ + _ + _ at last
  have hm := size_self m
  have hn := size_self n
  have hu := Nat.size_le_size h
  change _ ≤ (0:ℕ).size + (0:ℕ).size + _ + _ + _ + _ + _ at first
  have hz : (0:ℕ).size = 0 := rfl
  unfold cellBits
  omega

/-- The actual next address, including the sparse gap, without computing
the survivors in the upper bound. -/
theorem nextFree_bound (p : Plan) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d : ℕ) (b q : ℤ) :
    let u := (CleanList.survivors A t us raw p.cap).length
    let endAt := CleanSetup.nextFree (ListReturn.layout p A t us raw a d b q) u n
    endAt = p.free + cells m n raw.length us.length u ∧
    endAt ≤ p.free + cells m n raw.length us.length raw.length ∧
    endAt.size ≤ max p.free.size (cellBits m n raw.length.size us.length.size) + 1 := by
  intro u endAt
  have hu : u ≤ raw.length := List.length_filterMap_le ..
  have eq : endAt = _ := nextFree_eq p A t us raw a d b q u
  rw [eq]
  exact ⟨rfl, Nat.add_le_add_left (cells_mono le_rfl le_rfl le_rfl le_rfl hu) _,
    (size_add ..).trans (Nat.add_le_add_right
      (max_le_max le_rfl (cells_size _ _ _ _ hu)) _)⟩

/-- A common numerical upper bound for any prefix of a sequence of
allocations. No multiplicative factor is applied to the old cursor. -/
theorem accumulate {F : ℕ → ℕ} {N Δ : ℕ}
    (step : ∀ i < N, F (i+1) ≤ F i + Δ) {j : ℕ} (hj : j ≤ N) :
    F j ≤ F 0 + j*Δ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (step j hj).trans (Nat.add_le_add_right (ih (Nat.le_of_succ_le hj)) _)

/-- Width for every prefix. N may be exponential, or zero. -/
theorem accumulate_size {F : ℕ → ℕ} {N Δ : ℕ}
    (step : ∀ i < N, F (i+1) ≤ F i + Δ) {j : ℕ} (hj : j ≤ N) :
    (F j).size ≤ max (F 0).size (N.size + Δ.size) + 1 := by
  refine (Nat.size_le_size (accumulate step hj)).trans ((size_add ..).trans ?_)
  exact Nat.add_le_add_right (max_le_max le_rfl
    ((size_mul ..).trans (Nat.add_le_add_right (Nat.size_le_size hj) _))) _

#print axioms cells
#print axioms cellBits
#print axioms cells_size
#print axioms nextFree_bound
#print axioms accumulate_size

end CVPRelease.FinishRate
