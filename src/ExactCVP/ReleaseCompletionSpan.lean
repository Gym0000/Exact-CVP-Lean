import ExactCVP.ReleaseCompletionFold

/-!
# Integral relations among completion columns

At a nonzero entry the inverse expresses the old coordinate column as
`gcdB • newPivot + (oldGcd / newGcd) • newComplement`. At each later step
both mixed indices belong to the set of available columns. The same inverse
therefore carries the correction forward over the integers.
-/

namespace CVPRelease.Completion

open LinftySVP.Layered.Main
open LinftySVP.Layered.Main.C5

variable {d : ℕ}

/-- Multiplier at a non-pivot coordinate with previous gcd `g` and entry `b`.
A skipped coordinate needs no scaling, including when the prefix is zero. -/
def multiplier (g b : ℤ) : ℤ :=
  if b = 0 then 1 else g / (Int.gcd g b : ℤ)

namespace Fold

/-- Read the two columns of the inverse operation, retaining both signs. -/
theorem mix_recover (W : Change d) (o k : Fin d) (ne : k ≠ o)
    (a b c t : ℤ) (det : a*t + b*c = 1) :
    let V := mixCols W o k a b c t
    W.col o = t • V.col o + (-b) • V.col k ∧
    W.col k = c • V.col o + a • V.col k := by
  let V := mixCols W o k a b c t
  have undo : W = mixCols V o k t (-b) (-c) a := (mix_undo W o k ne a b c t det).symm
  constructor
  · calc
      W.col o = (mixCols V o k t (-b) (-c) a).col o :=
        congrArg (fun M : Change d => M.col o) undo
      _ = t • V.col o + (-b) • V.col k := by
        funext i
        simp only [Matrix.col_apply, mixCols, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  · calc
      W.col k = (mixCols V o k t (-b) (-c) a).col k :=
        congrArg (fun M : Change d => M.col k) undo
      _ = c • V.col o + a • V.col k := by
        funext i
        simp only [Matrix.col_apply, mixCols, ite_eq_right ne, ite_true, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        ring

private theorem mix_other (W : Change d) (o k : Fin d) (a b c t : ℤ)
    (l : Fin d) (lo : l ≠ o) (lk : l ≠ k) :
    (mixCols W o k a b c t).col l = W.col l := by
  funext i
  simp only [Matrix.col_apply, mixCols, ite_eq_right lo, ite_eq_right lk]

/-- If both mixed indices are available, every old integral combination is
still available. This applies to the pivot and the columns later than `j`. -/
theorem mix_span (W : Change d) (o k : Fin d) (ne : k ≠ o)
    (a b c t : ℤ) (det : a*t + b*c = 1)
    (I : Set (Fin d)) (ho : o ∈ I) (hk : k ∈ I) :
    Submodule.span ℤ (W.col '' I) ≤
      Submodule.span ℤ ((mixCols W o k a b c t).col '' I) := by
  let V := mixCols W o k a b c t
  let S := Submodule.span ℤ (V.col '' I)
  have mem (l : Fin d) (hl : l ∈ I) : V.col l ∈ S :=
    Submodule.subset_span ⟨l, hl, rfl⟩
  obtain ⟨pivot, other⟩ := mix_recover W o k ne a b c t det
  apply Submodule.span_le.mpr
  rintro _ ⟨l, hl, rfl⟩
  change W.col l ∈ S
  by_cases lo : l = o
  · rw [lo, pivot]
    exact S.add_mem (S.smul_mem t (mem o ho)) (S.smul_mem (-b) (mem k hk))
  by_cases lk : l = k
  · rw [lk, other]
    exact S.add_mem (S.smul_mem c (mem o ho)) (S.smul_mem a (mem k hk))
  rw [← mix_other W o k a b c t l lo lk]
  exact mem l hl

theorem step_other (z : Coeff d) (o k : Fin d) (s : ℤ × Change d)
    (l : Fin d) (lo : l ≠ o) (lk : l ≠ k) :
    (gcdStep z o s k).2.col l = s.2.col l := by
  unfold gcdStep
  split
  · rfl
  · exact mix_other _ _ _ _ _ _ _ l lo lk

theorem step_span (z : Coeff d) (o k : Fin d) (s : ℤ × Change d)
    (I : Set (Fin d)) (ho : o ∈ I) (hk : k ∈ I) :
    Submodule.span ℤ (s.2.col '' I) ≤
      Submodule.span ℤ ((gcdStep z o s k).2.col '' I) := by
  unfold gcdStep
  split
  · exact le_rfl
  · next h =>
    obtain ⟨ne, nz⟩ := not_or.mp h
    exact mix_span s.2 o k ne _ _ _ _ (bezout_det s.1 (z k) nz) I ho hk

/-- The relation introduced at step `j`. The correction at this point is
a multiple of the new pivot alone. -/
theorem step_new (z : Coeff d) (o j : Fin d) (s : ℤ × Change d) (oj : o < j)
    (inv : GcdInv z o (insert o (Finset.Iio j)) s) :
    let V := (gcdStep z o s j).2
    (z j = 0 → V.col j = Pi.single j 1) ∧
    multiplier ((Finset.Iio j).gcd z) (z j) • V.col j - Pi.single j 1 ∈
      Submodule.span ℤ (V.col '' {l | l = o ∨ j < l}) := by
  rw [Finset.insert_eq_of_mem (Finset.mem_Iio.mpr oj)] at inv
  have ej : s.2.col j = Pi.single j 1 := by
    funext i
    rw [Matrix.col_apply, inv.2.2.2 j (by simp), Matrix.one_apply, Pi.single_apply]
  by_cases zero : z j = 0
  · simp only [gcdStep, zero, or_true, ite_true, multiplier, one_smul, ej, sub_self]
    exact ⟨fun _ => trivial, Submodule.zero_mem _⟩
  let a := s.1 / (Int.gcd s.1 (z j) : ℤ)
  let b := z j / (Int.gcd s.1 (z j) : ℤ)
  let c := Int.gcdB s.1 (z j)
  let t := Int.gcdA s.1 (z j)
  let V := mixCols s.2 o j a b c t
  have back : s.2.col j = c • V.col o + a • V.col j :=
    (mix_recover s.2 o j oj.ne' a b c t (bezout_det s.1 (z j) zero)).2
  have corr : a • V.col j - Pi.single j 1 = (-c) • V.col o := by
    rw [← ej, back, neg_smul]
    abel
  have act := not_or.mpr ⟨oj.ne', zero⟩
  simp only [gcdStep, ite_eq_right act, multiplier, ite_eq_right zero, ← inv.1]
  refine ⟨fun h => (zero h).elim, ?_⟩
  change a • V.col j - Pi.single j 1 ∈ Submodule.span ℤ (V.col '' {l | l = o ∨ j < l})
  rw [corr]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, Or.inl rfl, rfl⟩)

/-- The correction for each processed non-pivot column is in the current
span of the pivot and the columns to its right. -/
private def Relations (z : Coeff d) (o : Fin d) (k : ℕ) (s : ℤ × Change d) : Prop :=
  ∀ j : Fin d, o < j → j.val < k →
    (z j = 0 → s.2.col j = Pi.single j 1) ∧
    multiplier ((Finset.Iio j).gcd z) (z j) • s.2.col j - Pi.single j 1 ∈
      Submodule.span ℤ (s.2.col '' {l | l = o ∨ j < l})

private theorem relations_step (z : Coeff d) (o k : Fin d) (s : ℤ × Change d)
    (inv : GcdInv z o (insert o (Finset.Iio k)) s) (prev : Relations z o k.val s) :
    Relations z o (k.val + 1) (gcdStep z o s k) := by
  intro j oj hj
  rcases lt_or_eq_of_le (show j ≤ k from Nat.le_of_lt_succ hj) with jk | rfl
  · rw [step_other z o k s j oj.ne' jk.ne]
    obtain ⟨skip, corr⟩ := prev j oj jk
    exact ⟨skip, step_span z o k s {l | l = o ∨ j < l} (.inl rfl) (.inr jk) corr⟩
  · exact step_new z o j s oj inv

theorem relations (z : Coeff d) (hd : 0 < d) (j : Fin d) (hj : 0 < j.val) :
    (z j = 0 → (C5.completion z).col j = Pi.single j 1) ∧
    multiplier ((Finset.Iio j).gcd z) (z j) • (C5.completion z).col j - Pi.single j 1 ∈
      Submodule.span ℤ ((C5.completion z).col '' {l | l = ⟨0,hd⟩ ∨ j < l}) := by
  let o : Fin d := ⟨0,hd⟩
  have start : Relations z o 0 ((z o).natAbs, gcdInit z o) :=
    fun _ _ h => (Nat.not_lt_zero _ h).elim
  exact (induction z hd (Relations z o) start (relations_step z o)).2 j hj j.isLt

end Fold

/-- A skipped non-pivot column is exactly its original coordinate vector. -/
theorem completion_col_of_zero (z : Coeff d) (j : Fin d) (hj : 0 < j.val) (hz : z j = 0) :
    (C5.completion z).col j = Pi.single j 1 :=
  (Fold.relations z (lt_trans hj j.isLt) j hj).1 hz

/-- Exact integral relation, valid even for zero prefixes. In particular the
correction never involves a complement with index at most `j`. -/
theorem completion_relation (z : Coeff d) (hd : 0 < d) (j : Fin d) (hj : 0 < j.val) :
    ∃ v ∈ Submodule.span ℤ ((C5.completion z).col '' {l | l = ⟨0,hd⟩ ∨ j < l}),
      multiplier ((Finset.Iio j).gcd z) (z j) • (C5.completion z).col j =
        Pi.single j 1 + v :=
  ⟨_, (Fold.relations z hd j hj).2, (add_sub_cancel ..).symm⟩

/-- The only possible obstruction is a nonzero entry preceded entirely by
zeros. The normalized gcd is nonnegative regardless of the input signs. -/
theorem multiplier_pos_iff (z : Coeff d) (j : Fin d) :
    1 ≤ multiplier ((Finset.Iio j).gcd z) (z j) ↔
      z j = 0 ∨ ∃ i < j, z i ≠ 0 := by
  by_cases zero : z j = 0
  · simp [multiplier, zero]
  simp only [multiplier, zero, false_or]
  constructor
  · intro h
    by_contra no
    have hg : (Finset.Iio j).gcd z = 0 := Finset.gcd_eq_zero_iff.mpr fun i hi =>
      by_contra fun nz => no ⟨i, Finset.mem_Iio.mp hi, nz⟩
    simp [hg] at h
  · rintro ⟨i, ij, nz⟩
    have ne : (Finset.Iio j).gcd z ≠ 0 := fun h =>
      nz (Finset.gcd_eq_zero_iff.mp h i (Finset.mem_Iio.mpr ij))
    have nonneg : 0 ≤ (Finset.Iio j).gcd z := by
      simpa only [Int.abs_eq_normalize, Finset.normalize_gcd] using
        abs_nonneg ((Finset.Iio j).gcd z)
    exact Int.ediv_pos_of_pos_of_dvd (lt_of_le_of_ne nonneg ne.symm)
      (Int.natCast_nonneg _) (Int.gcd_dvd_left _ _)

/-- Unimodularity forces the multiplier to be unique, even when it is zero. -/
theorem completion_multiplier_eq (z : Coeff d) (hd : 0 < d) (j : Fin d) (hj : 0 < j.val)
    {a : ℤ} {v : Coeff d}
    (hv : v ∈ Submodule.span ℤ ((C5.completion z).col '' {l | l = ⟨0,hd⟩ ∨ j < l}))
    (eq : a • (C5.completion z).col j = Pi.single j 1 + v) :
    a = multiplier ((Finset.Iio j).gcd z) (z j) := by
  obtain ⟨w, hw, rel⟩ := completion_relation z hd j hj
  have indep := Matrix.linearIndependent_cols_of_det_ne_zero (Fold.result z hd).2.1.ne_zero
  have subset : {l : Fin d | l = ⟨0,hd⟩ ∨ j < l} ⊆ Set.univ \ {j} := by
    intro l hl
    refine ⟨Set.mem_univ _, ?_⟩
    change l ≠ j
    rcases hl with rfl | lt
    · exact (show (⟨0,hd⟩ : Fin d) < j from hj).ne
    · exact lt.ne'
  apply sub_eq_zero.mp
  apply indep.eq_zero_of_smul_mem_span j
  refine Submodule.span_mono (Set.image_mono subset) ?_
  rw [sub_smul, eq, rel, add_sub_add_left_eq_sub]
  exact Submodule.sub_mem _ hv hw

/-- Exact criterion for a positive multiplier, including inputs with leading
zeros. At the first nonzero index after a zero pivot no positive one exists. -/
theorem completion_span_iff (z : Coeff d) (hd : 0 < d) (j : Fin d) (hj : 0 < j.val) :
    (∃ a : ℤ, 1 ≤ a ∧
      ∃ v ∈ Submodule.span ℤ ((C5.completion z).col '' {l | l = ⟨0,hd⟩ ∨ j < l}),
        a • (C5.completion z).col j = Pi.single j 1 + v) ↔
    z j = 0 ∨ ∃ i < j, z i ≠ 0 := by
  rw [← multiplier_pos_iff]
  constructor
  · rintro ⟨a, ha, v, hv, eq⟩
    rwa [← completion_multiplier_eq z hd j hj hv eq]
  · exact fun h => ⟨_, h, completion_relation z hd j hj⟩

/-- Reverse-order completion. The correction is an integral combination of
the first column and strictly later complements, and the scale is positive. -/
theorem completion_span (z : Coeff d) (hd : 0 < d) (hz : z ⟨0,hd⟩ ≠ 0)
    (j : Fin d) (hj : 0 < j.val) :
    ∃ a : ℤ, 1 ≤ a ∧
      ∃ v ∈ Submodule.span ℤ ((C5.completion z).col '' {l | l = ⟨0,hd⟩ ∨ j < l}),
        a • (C5.completion z).col j = Pi.single j 1 + v :=
  (completion_span_iff z hd j hj).mpr (.inr ⟨⟨0,hd⟩, hj, hz⟩)

end CVPRelease.Completion
