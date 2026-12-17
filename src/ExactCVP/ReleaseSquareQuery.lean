import ExactCVP.ReleaseMetricFactor
import ExactCVP.ReleaseRoundDown

/-!
# A computable square rational request for exact rectangular SVP

The program uses the squared integer length of one particular column. It
does not compute a minimum. The output coefficient vector can be taken
unchanged. Here we prove the arithmetic reduction, not a RAM cost theorem.
-/
namespace CVPRelease.SquareQuery
open CVPBase.Distance MetricFactor

def product : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | _+1, f => f Arithmetic.first * product (fun i => f i.succ)

def total : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _+1, f => f Arithmetic.first + total (fun i => f i.succ)

theorem product_eq {n : ℕ} (f : Fin n → ℕ) : product f = ∏ i, f i := by
  induction n with
  | zero => simp [product]
  | succ n ih => rw [product, Fin.prod_univ_succ, ih, Arithmetic.first_eq]

theorem total_eq {n : ℕ} (f : Fin n → ℤ) : total f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Fin.sum_univ_succ, ih, Arithmetic.first_eq]

variable {m n : ℕ} (B : Spec.Basis m n)

/-- The empty coefficient tuple is never sent to a shortest-vector solver. -/
def reference (n : ℕ) : Spec.Coeff n := fun i => if i.val = 0 then 1 else 0

theorem reference_ne (hn : 0 < n) : reference n ≠ 0 := by
  intro h
  have impossible : (1:ℤ) = 0 := congrFun h ⟨0,hn⟩
  exact one_ne_zero impossible

def common := product fun i => product fun j => (B i j).den

theorem common_eq : common B = denominator B 0 := by
  simp only [common, product_eq, denominator, Pi.zero_apply, Rat.den_zero, one_mul]

def columnKey : ℤ :=
  let D := common B
  total fun i =>
    let v := total fun j => clear D (B i j) * reference n j
    v*v

theorem columnKey_eq : columnKey B = key B 0 (reference n) := by
  have zero (d : ℕ) : clear d 0 = 0 := by simp [clear]
  simp only [columnKey,common_eq,total_eq,key,Pi.zero_apply,zero,sub_zero,pow_two]

def multiplier (M : ℕ) (d : ℚ) : ℚ :=
  let xy := RoundDown.words d M
  Arithmetic.reduce (xy.1 : ℤ) xy.2

theorem multiplier_eq (M : ℕ) (d : ℚ) : multiplier M d = RoundDown.value d M := by
  simp only [multiplier,Arithmetic.reduce_eq,Rat.mkRat_eq_div,Int.cast_natCast,RoundDown.value]

def scales : Fin n → ℚ :=
  let D := (factor B).d
  let M := (columnKey B).natAbs
  fun i => multiplier M (D i)

def query : Spec.Basis n n := square B (scales B)

theorem metric (full : LinearIndependent ℚ B.col) :
    LinearIndependent ℚ (query B).col ∧
      ∀ z, (1-SquareBridge.tolerance B (reference n))*squared B 0 z ≤ squared (query B) 0 z ∧
        squared (query B) 0 z ≤ squared B 0 z := by
  have h (i : Fin n) : 0 < scales B i ∧
      (1-SquareBridge.tolerance B (reference n))*(factor B).d i ≤ scales B i ^ 2 ∧
      scales B i ^ 2 ≤ (factor B).d i := by
    simp only [scales,columnKey_eq,multiplier_eq]
    exact RoundDown.factor B (reference n) (d_pos full i)
  exact perturbation B (fun i => (h i).1) (fun i => (h i).2)

theorem exact (hn : 0 < n) (full : LinearIndependent ℚ B.col) :
    LinearIndependent ℚ (query B).col ∧ ∀ z, Spec.Shortest (query B) z → Spec.Shortest B z := by
  obtain ⟨ok,dist⟩ := metric B full
  exact ⟨ok,SquareBridge.preserve B _ _ (reference_ne hn) dist⟩

end CVPRelease.SquareQuery
