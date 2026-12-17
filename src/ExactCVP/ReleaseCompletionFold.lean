import LinftySVP.Layered.Proofs.C5.Arithmetic
import Mathlib

/-!
# The integer fold in C5 completion

The two-column inverse, determinant and prefix-gcd arguments below are adapted
from the earlier LinftySVP/Layered/Proofs/C5/Arithmetic.lean, section
`ArithmeticProof` (GDD26, Appendix A.4). The host retains the executable and
`fold_indices`. We expose the prefix invariant to additional induction
predicates, so the same run can also certify relations among the columns.
-/

namespace CVPRelease.Completion

open LinftySVP.Layered.Main
open LinftySVP.Layered.Main.C5

namespace Fold

/-- Simultaneously replace columns o and j by the two indicated combinations. -/
def mixCols {d} (W : Change d) (o j : Fin d) (a b c t : ℤ) : Change d :=
  fun i l => if l = o then W i o * a + W i j * b
    else if l = j then -W i o * c + W i j * t else W i l

private theorem mix_mul {d} (A W : Change d) (o j : Fin d) (a b c t : ℤ) :
    A * mixCols W o j a b c t = mixCols (A*W) o j a b c t := by
  ext i k
  by_cases ko : k = o
  · subst k
    simp only [Matrix.mul_apply,mixCols,ite_true,mul_add,Finset.sum_add_distrib,
      Finset.sum_mul,mul_assoc]
  by_cases kj : k = j
  · subst k
    simp only [Matrix.mul_apply,mixCols,ite_eq_right ko,ite_true,mul_add,neg_mul,mul_neg,
      Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_mul,mul_assoc]
  · simp only [Matrix.mul_apply,mixCols,ite_eq_right ko,ite_eq_right kj]

/-- Both the determinant proof and the span proof use this integral inverse. -/
theorem mix_undo {d} (T : Change d) (o j : Fin d) (ne : j ≠ o)
    (a b c t : ℤ) (det : a*t+b*c = 1) :
    mixCols (mixCols T o j a b c t) o j t (-b) (-c) a = T := by
  ext i k
  by_cases ko : k = o
  · subst k
    simp only [mixCols,ite_true,ite_eq_right ne]
    linear_combination T i o * det
  by_cases kj : k = j
  · subst k
    simp only [mixCols,ite_true,ite_eq_right ne]
    linear_combination T i j * det
  · simp only [mixCols,ite_eq_right ko,ite_eq_right kj]

private theorem mix_unit {d} (W : Change d) (hw : IsUnit W.det) (o j : Fin d) (ne : j ≠ o)
    (a b c t : ℤ) (det : a*t+b*c = 1) : IsUnit (mixCols W o j a b c t).det := by
  let E := mixCols (1 : Change d) o j a b c t
  have he : IsUnit E.det := by
    apply Matrix.isUnit_det_of_right_inverse (B := mixCols 1 o j t (-b) (-c) a)
    rw [mix_mul,Matrix.mul_one]
    exact mix_undo 1 o j ne a b c t det
  have factor := mix_mul W 1 o j a b c t
  rw [Matrix.mul_one] at factor
  rw [← factor,Matrix.det_mul]
  exact hw.mul he

/-- The initial signed identity uses the sign of the pivot entry. -/
def gcdInit {d} (z : Coeff d) (o : Fin d) : Change d :=
  fun i j => if i = o ∧ j = o then (if z o < 0 then -1 else 1) else if i = j then 1 else 0

/-- One C5 iteration with the same skip test and Bézout coefficients. -/
def gcdStep {d} (z : Coeff d) (o : Fin d) (s : ℤ × Change d) (j : Fin d) :
    ℤ × Change d :=
  if j = o ∨ z j = 0 then s else
    let a := s.1
    let b := z j
    let g : ℤ := Int.gcd a b
    (g, mixCols s.2 o j (a/g) (b/g) (Int.gcdB a b) (Int.gcdA a b))

/-- The executable fold without the host's array materialization. -/
def run {d : ℕ} (z : Coeff d) : Change d :=
  if hd : 0 < d then
    let o : Fin d := ⟨0,hd⟩
    ((List.finRange d).foldl (gcdStep z o) ((z o).natAbs, gcdInit z o)).2
  else fun i j => if i = j then 1 else 0

/-- The host's table reads preserve the matrix at every step. -/
theorem run_eq_completion {d : ℕ} (z : Coeff d) : run z = C5.completion z := by
  simp only [run, C5.completion, matrixView_read]
  rfl

/-- The first column multiplied by the prefix gcd recovers the processed coordinates.
Columns outside the processed set still agree with the identity. -/
def GcdInv {d} (z : Coeff d) (o : Fin d) (S : Finset (Fin d)) (s : ℤ × Change d) : Prop :=
  s.1 = S.gcd z ∧ IsUnit s.2.det ∧
    (∀ i, s.2 i o * s.1 = if i ∈ S then z i else 0) ∧
    ∀ j, j ∉ S → ∀ i, s.2 i j = (1 : Change d) i j

theorem gcd_init {d} (z : Coeff d) (o : Fin d) :
    GcdInv z o {o} ((z o).natAbs,gcdInit z o) := by
  have diag : gcdInit z o = Matrix.diagonal (fun i => if i = o ∧ z o < 0 then -1 else (1 : ℤ)) := by
    ext i j
    by_cases ij : i = j
    · subst j
      by_cases io : i = o <;> simp [gcdInit,io]
    · by_cases io : i = o <;> by_cases jo : j = o <;>
        simp_all [gcdInit]
  refine ⟨by simp [Int.abs_eq_normalize],?_,?_,?_⟩
  · rw [diag,Matrix.det_diagonal]
    apply IsUnit.prod_iff.mpr
    intro i _
    split <;> simp
  · intro i
    by_cases io : i = o
    · subst i
      by_cases hn : z o < 0
      · simp [gcdInit,hn,abs_of_neg hn]
      · simp [gcdInit,hn,abs_of_nonneg (le_of_not_gt hn)]
    · simp [gcdInit,io]
  · intro j hj i
    simp [gcdInit,(by simpa using hj),Matrix.one_apply]

theorem bezout_det (a b : ℤ) (hb : b ≠ 0) :
    let g : ℤ := Int.gcd a b
    (a/g)*Int.gcdA a b + (b/g)*Int.gcdB a b = 1 := by
  let g : ℤ := Int.gcd a b
  have nz : g ≠ 0 := by
    dsimp [g]
    exact_mod_cast (Int.gcd_pos_of_ne_zero_right a hb).ne'
  apply mul_right_cancel₀ nz
  change ((a/g)*Int.gcdA a b + (b/g)*Int.gcdB a b)*g = 1*g
  calc
    _ = (a/g*g)*Int.gcdA a b + (b/g*g)*Int.gcdB a b := by ring
    _ = _ := by rw [Int.ediv_mul_cancel (Int.gcd_dvd_left a b),
      Int.ediv_mul_cancel (Int.gcd_dvd_right a b),one_mul,← Int.gcd_eq_gcd_ab]

theorem gcd_step {d} (z : Coeff d) (o j : Fin d) (S : Finset (Fin d)) (s : ℤ × Change d)
    (ho : o ∈ S) (fresh : j = o ∨ j ∉ S) (inv : GcdInv z o S s) :
    GcdInv z o (insert j S) (gcdStep z o s j) := by
  by_cases jo : j = o
  · subst j
    simpa [gcdStep,Finset.insert_eq_of_mem ho] using inv
  have hj := fresh.resolve_left jo
  obtain ⟨hg,hu,hcol,htail⟩ := inv
  by_cases bz : z j = 0
  · simp only [gcdStep,bz,or_true,ite_true]
    refine ⟨?_,hu,?_,?_⟩
    · rw [Finset.gcd_insert,bz,gcd_zero_left,Finset.normalize_gcd,hg]
    · intro i
      rw [hcol]
      by_cases ij : i = j
      · subst i
        simp [hj,bz]
      · simp [ij]
    · intro l hl i
      exact htail l (fun e => hl (Finset.mem_insert_of_mem e)) i
  · let a := s.1
    let b := z j
    let g : ℤ := Int.gcd a b
    have notSkipped : ¬ (j = o ∨ z j = 0) := not_or.mpr ⟨jo,bz⟩
    simp only [gcdStep,ite_eq_right notSkipped]
    refine ⟨?_,mix_unit s.2 hu o j jo _ _ _ _ (bezout_det a b bz),?_,?_⟩
    · rw [Int.coe_gcd,hg,Finset.gcd_insert,gcd_comm]
    · intro i
      simp only [mixCols,ite_true]
      change (s.2 i o*(a/g) + s.2 i j*(b/g))*g = _
      rw [add_mul,mul_assoc,mul_assoc,Int.ediv_mul_cancel (Int.gcd_dvd_left a b),
        Int.ediv_mul_cancel (Int.gcd_dvd_right a b)]
      change s.2 i o*s.1 + s.2 i j*z j = _
      rw [hcol,htail j hj,Matrix.one_apply]
      by_cases ij : i = j
      · subst i
        simp [hj]
      · simp [ij]
    · intro l hl i
      have lj : l ≠ j := fun e => hl (e ▸ Finset.mem_insert_self j S)
      have ls : l ∉ S := fun e => hl (Finset.mem_insert_of_mem e)
      have lo : l ≠ o := fun e => ls (e ▸ ho)
      simpa only [mixCols,ite_eq_right lo,ite_eq_right lj] using htail l ls i

/-- Induct over the actual indices, carrying an extra assertion about the
state. The executable tabulates each step, which preserves its entries. -/
theorem induction {d : ℕ} (z : Coeff d) (hd : 0 < d)
    (P : ℕ → ℤ × Change d → Prop)
    (start : P 0 ((z ⟨0,hd⟩).natAbs, gcdInit z ⟨0,hd⟩))
    (step : ∀ (j : Fin d) s, GcdInv z ⟨0,hd⟩ (insert ⟨0,hd⟩ (Finset.Iio j)) s →
      P j.val s → P (j.val + 1) (gcdStep z ⟨0,hd⟩ s j)) :
    GcdInv z ⟨0,hd⟩ Finset.univ (Finset.univ.gcd z, C5.completion z) ∧
      P d (Finset.univ.gcd z, C5.completion z) := by
  let o : Fin d := ⟨0,hd⟩
  let init : ℤ × Change d := ((z o).natAbs, gcdInit z o)
  let out := (List.finRange d).foldl (gcdStep z o) init
  -- The pivot is present even before the first (skipped) iteration.
  let S (k : ℕ) := insert o (Finset.univ.filter (fun i : Fin d => i.val < k))
  have before (j : Fin d) : S j.val = insert o (Finset.Iio j) := by
    ext i
    simp [S]
  have after (j : Fin d) : S (j.val + 1) = insert j (S j.val) := by
    ext i
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  have final : GcdInv z o (S d) out ∧ P d out := by
    apply ArithmeticProof.fold_indices (gcdStep z o) init
      (fun k s => GcdInv z o (S k) s ∧ P k s)
    · exact ⟨by simpa [S, init] using gcd_init z o, start⟩
    · intro j s hs
      refine ⟨?_, step j s (before j ▸ hs.1) hs.2⟩
      rw [after]
      apply gcd_step z o j _ s (Finset.mem_insert_self ..) _ hs.1
      by_cases e : j = o
      · exact Or.inl e
      · exact Or.inr (by simp [e])
  have full : S d = Finset.univ := Finset.eq_univ_of_forall fun i => by simp [S]
  rw [full] at final
  have readback : C5.completion z = out.2 := by
    rw [← run_eq_completion]
    exact dite_eq_left hd
  rw [readback, ← final.1.1]
  exact final

/-- The determinant and scaled pivot invariant at the executable output. -/
theorem result {d : ℕ} (z : Coeff d) (hd : 0 < d) :
    GcdInv z ⟨0,hd⟩ Finset.univ (Finset.univ.gcd z, C5.completion z) :=
  (induction z hd (fun _ _ => True) trivial (fun _ _ _ _ => trivial)).1

end Fold

end CVPRelease.Completion
