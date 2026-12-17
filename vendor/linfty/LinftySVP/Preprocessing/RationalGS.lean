module

public import LinftySVP.Preprocessing.MatrixEncoding

@[expose] public section


/-!
# Cached finite rational Gram--Schmidt and inverse-free projection

Finite rational definitions and their proofs are adapted from FasterSVP commit
`d8186b6ad658de94fc5fc63c4c8027f9c1525904`, A4ProgramRoundCompileProjectionArithmetic.lean.
Only frozen mathematical modules and T21 adapters are imported, never the source
compiler chain. Definitions below use no real arithmetic or Classical.choose.
They are executable Lean functions; a public-RAM realization and its complete
instruction/bit-cost analysis remain separate obligations.
-/

namespace LinftySVP.Preprocessing

open FasterSVP.GDD26 FasterSVP.GDD26.A4Math InnerProductSpace

def component {m : ℕ} (u v : Fin m → ℚ) : Fin m → ℚ :=
  ((u ⬝ᵥ v) / (u ⬝ᵥ u)) • u

def gsTable {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) :
    ℕ → Fin d → (Fin m → ℚ)
  | 0 => 0
  | k + 1 =>
    let T := gsTable B k
    if hk : k < d then
      let j : Fin d := ⟨k, hk⟩
      Function.update T j (col B j - ∑ a ∈ Finset.Iio j, component (T a) (col B j))
    else T

def gsData {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) :
    ℕ → Vector (Vector ℚ m) d
  | 0 => Vector.replicate d (Vector.replicate m 0)
  | k + 1 =>
    let T := gsData B k
    if hk : k < d then
      let j : Fin d := ⟨k, hk⟩
      let U := Vector.ofFn fun r => B r j -
        ∑ a ∈ Finset.Iio j, component (fun t => T[a][t]) (col B j) r
      T.set k U hk
    else T

theorem gsData_eq_table {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (k : ℕ)
    (j : Fin d) (r : Fin m) : (gsData B k)[j][r] = gsTable B k j r := by
  induction k generalizing j r with
  | zero => simp [gsData, gsTable]
  | succ k ih =>
    by_cases hk : k < d
    · simp only [gsData, gsTable, dite_eq_left hk]
      have hT (a : Fin d) : (fun t : Fin m => (gsData B k)[a][t]) = gsTable B k a := by
        funext t
        exact ih a t
      by_cases hj : j.val = k
      · have hj' : j = (⟨k, hk⟩ : Fin d) := Fin.ext hj
        subst j
        simp only [Fin.getElem_fin, Vector.getElem_set_self, Vector.getElem_ofFn,
          Function.update_self, Pi.sub_apply, Finset.sum_apply]
        change B r ⟨k, hk⟩ - ∑ a ∈ Finset.Iio (⟨k, hk⟩ : Fin d),
            component (fun t : Fin m => (gsData B k)[a][t]) (col B ⟨k, hk⟩) r = _
        simp only [hT]
        rfl
      · have hj' : j ≠ (⟨k, hk⟩ : Fin d) := fun e => hj (congrArg Fin.val e)
        simp only [Fin.getElem_fin, Vector.getElem_set_ne hk j.isLt (Ne.symm hj)]
        rw [Function.update_of_ne hj']
        exact ih j r
    · simpa [gsData, gsTable, hk] using ih j r

def rationalGS {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) : Fin d → Fin m → ℚ :=
  let T := gsData B d
  fun j r => T[j][r]

theorem rationalGS_eq_table {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) :
    rationalGS B = gsTable B d := by
  funext j r
  exact gsData_eq_table B d j r

theorem toE_sum {m : ℕ} {α : Type*} (s : Finset α) (v : α → Fin m → ℚ) :
    toE (∑ a ∈ s, v a) = ∑ a ∈ s, toE (v a) := by
  ext r
  simp [toE]

theorem toE_component {m : ℕ} (u v : Fin m → ℚ) :
    toE (component u v) =
      (inner ℝ (toE u) (toE v) / ‖toE u‖ ^ 2) • toE u := by
  rw [component, toE_smul]
  congr 1
  rw [Rat.cast_div, ← inner_toE, ← inner_toE, real_inner_self_eq_norm_sq]

theorem gsTable_spec {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (k : ℕ)
    (j : Fin d) (hj : j.val < k) : toE (gsTable B k j) = gs B j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < d
    · simp only [gsTable, dite_eq_left hk]
      by_cases he : j = (⟨k, hk⟩ : Fin d)
      · subst j
        simp only [Function.update_self]
        rw [toE_sub, toE_sum]
        rw [gs, gramSchmidt_def]
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        have hai : a < (⟨k, hk⟩ : Fin d) := Finset.mem_Iio.mp ha
        rw [toE_component, ih a hai]
        rw [Submodule.starProjection_singleton]
        rfl
      · rw [Function.update_of_ne he]
        have hval : j.val ≠ k := fun e => he (Fin.ext e)
        exact ih j (by omega)
    · simpa only [gsTable, dite_eq_right hk] using ih j (by have := j.isLt; omega)

theorem rationalGS_spec {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (j : Fin d) :
    toE (rationalGS B j) = gs B j := by
  rw [rationalGS_eq_table]
  exact gsTable_spec B d j j.isLt

def residual {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (j : Fin d) (v : Fin m → ℚ) : Fin m → ℚ :=
  v - ∑ a ∈ Finset.Iio j, component (rationalGS B a) v

theorem toE_residual {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (j : Fin d) (v : Fin m → ℚ) :
    toE (residual B j v) = toE v -
      ∑ a ∈ Finset.Iio j, (inner ℝ (gs B a) (toE v) / ‖gs B a‖ ^ 2) • gs B a := by
  simp only [residual, toE_sub, toE_sum, toE_component, rationalGS_spec]

theorem residual_sub_mem_prefix {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (j : Fin d) (v : Fin m → ℚ) :
    toE v - toE (residual B j v) ∈
      Submodule.span ℝ ((fun a => toE (col B a)) '' Set.Iio j) := by
  rw [toE_residual, sub_sub_cancel, ← span_gramSchmidt_Iio ℝ]
  apply Submodule.sum_mem
  intro a ha
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Finset.mem_Iio.mp ha, rfl⟩)

theorem residual_orthogonal {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (j : Fin d) (v : Fin m → ℚ) :
    toE (residual B j v) ∈
      (Submodule.span ℝ ((fun a => toE (col B a)) '' Set.Iio j))ᗮ := by
  have hinner (a : Fin d) (ha : a < j) :
      inner ℝ (gs B a) (toE (residual B j v)) = 0 := by
    rw [toE_residual, inner_sub_right, inner_sum]
    have hs : (∑ b ∈ Finset.Iio j,
        inner ℝ (gs B a)
          ((inner ℝ (gs B b) (toE v) / ‖gs B b‖ ^ 2) • gs B b)) =
        inner ℝ (gs B a) (toE v) := by
      rw [Finset.sum_eq_single a]
      · by_cases hz : gs B a = 0
        · simp [hz]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]
      · intro b _ hba
        rw [inner_smul_right]
        have ho : inner ℝ (gs B a) (gs B b) = 0 :=
          gramSchmidt_orthogonal ℝ _ hba.symm
        rw [ho, mul_zero]
      · simp [Finset.mem_Iio.mpr ha]
    rw [hs, sub_self]
  rw [← span_gramSchmidt_Iio ℝ]
  apply (Submodule.mem_orthogonal' _ _).2
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [real_inner_comm]
      exact hinner a ha
  | zero => simp
  | add x y hx hy ihx ihy => simp [inner_add_right, ihx, ihy]
  | smul a x hx ih => simp [inner_smul_right, ih]

theorem toE_injective {m : ℕ} : Function.Injective (toE (m := m)) := by
  intro u v huv
  funext r
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x r) huv
  change (u r : ℝ) = (v r : ℝ) at h
  exact_mod_cast h

theorem residual_eq_projection {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (j : Fin d) (hF : FullColRank (prefixMatrix B j)) (v : Fin m → ℚ) :
    residual B j v = (A4.orthogonalProjection (prefixMatrix B j)).mulVec v := by
  let P := Submodule.span ℝ ((fun a => toE (col B a)) '' Set.Iio j)
  let p := (A4.orthogonalProjection (prefixMatrix B j)).mulVec v
  have hp : toE v - toE p ∈ P := by
    dsimp [P, p]
    rw [← toE_sub, A4.orthogonalProjection_residual, prefixMatrix_image]
    exact toE_mulVec_mem_span _ _
  have hpo : toE p ∈ Pᗮ := by
    dsimp [P, p]
    rw [prefixMatrix_image]
    exact projection_toE_orthogonal _ hF _
  have hd : toE (residual B j v) - toE p ∈ P := by
    convert P.sub_mem hp (residual_sub_mem_prefix B j v) using 1
    abel
  have ho : toE (residual B j v) - toE p ∈ Pᗮ :=
    Pᗮ.sub_mem (residual_orthogonal B j v) hpo
  have hz : toE (residual B j v) - toE p ∈ P ⊓ Pᗮ := ⟨hd, ho⟩
  rw [P.inf_orthogonal_eq_bot] at hz
  exact toE_injective (sub_eq_zero.mp hz)

theorem encVec_col_le_size {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (j : Fin d) :
    (encVec (col A j)).length ≤ size A := by
  rw [length_encVec, Encoding.size_eq_sum]
  have h : (∑ r : Fin m, (encRat (A r j)).length) ≤
      ∑ r : Fin m, ∑ c : Fin d, (encRat (A r c)).length := by
    apply Finset.sum_le_sum
    intro r _
    exact Finset.single_le_sum (f := fun c : Fin d => (encRat (A r c)).length)
      (fun c _ => Nat.zero_le _) (Finset.mem_univ j)
  change (∑ r : Fin m, (encRat (A r j)).length) ≤ _
  omega

end LinftySVP.Preprocessing
