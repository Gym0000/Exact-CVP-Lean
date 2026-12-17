import ExactCVP.ReleaseSpineBudgetBoundary

/-!
# An unreduced independent basis at the exact positive threshold

The first column has length three and the second has length one.
Choose the last column beyond every lower window. The filter accepts
d = 1 at equality, then the single rank-one emission is payable.
-/

namespace CVPRelease.SpineBudget.Boundary

open CVPBase (rationalGS gsLengthSq gsCoeff gsCoordinate)
open SpineLaw (edges confidence rank)
open scoped Matrix

def entry (D : ℚ) (j : Fin 17) : ℚ :=
  if j.val = 16 then D else if j.val = 0 then RationalChart.Exact.integer 3
    else RationalChart.Exact.integer 1

theorem entry_eq (D : ℚ) (j : Fin 17) :
    entry D j = if j.val = 16 then D else if j.val = 0 then 3 else 1 := by
  norm_num [entry,RationalChart.Exact.integer_eq]

def diagonal (D : ℚ) : Spec.Basis 17 17 := fun r j => if r = j then entry D j else RationalChart.Exact.zero

theorem perpendicular (D : ℚ) (i j : Fin 17) (h : i ≠ j) :
    (diagonal D).col i ⬝ᵥ (diagonal D).col j = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  by_cases eq : r = i
  · subst r
    simp [Matrix.col_apply,diagonal,RationalChart.Exact.zero_eq,h]
  · simp [Matrix.col_apply,diagonal,RationalChart.Exact.zero_eq,eq]

theorem orthogonal (D : ℚ) (j : Fin 17) :
    rationalGS (diagonal D) j = (diagonal D).col j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [CVPBase.rationalGS_eq_sub_sum]
    suffices hz : ∑ i ∈ Finset.Iio j, gsCoeff (diagonal D) i j • rationalGS (diagonal D) i = 0 by
      rw [hz,sub_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have lt := Finset.mem_Iio.mp hi
    rw [gsCoeff,gsCoordinate,ih i lt,perpendicular D i j lt.ne,zero_div,zero_smul]

theorem length_sq (D : ℚ) (j : Fin 17) : Projector.squares (diagonal D) j = (entry D j)^2 := by
  rw [Projector.squares_eq,gsLengthSq,orthogonal,dotProduct,Finset.sum_eq_single j]
  · simp [Matrix.col_apply,diagonal,pow_two]
  · intro i _ hi
    simp [Matrix.col_apply,diagonal,RationalChart.Exact.zero_eq,hi]
  · simp

theorem independent {D : ℚ} (hd : 0 < D) : LinearIndependent ℚ (diagonal D).col := by
  rw [CVPBase.linearIndependent_iff_gsLengthSq_pos]
  intro i
  rw [← Projector.squares_eq,length_sq,entry_eq]
  split
  · exact pow_pos hd _
  · split <;> norm_num

theorem unreduced (D : ℚ) : ¬ Projector.Reduced (diagonal D) := by
  let z : Fin 17 → ℤ := fun i => if i = 1 then 1 else 0
  have nz : z ≠ 0 := by
    intro eq
    have := congrFun eq 1
    simp [z] at this
  have size : CVPBase.Distance.squared (diagonal D) 0 z = 1 := by
    unfold CVPBase.Distance.squared
    have inner (i : Fin 17) : (∑ j, diagonal D i j * (z j : ℚ)) = diagonal D i 1 := by
      simp [z]
    simp only [inner, Pi.zero_apply,sub_zero]
    rw [Finset.sum_eq_single (1 : Fin 17)]
    · norm_num [diagonal,entry_eq]
    · intro i _ ne
      simp [diagonal,RationalChart.Exact.zero_eq,ne]
    · simp
  intro reduced
  have test : Projector.squares (diagonal D) 0 ≤
      4 * CVPBase.Distance.squared (Projector.image (diagonal D) 0) 0 z := reduced 0 z nz
  rw [length_sq,Projector.image_zero,size] at test
  norm_num [entry_eq] at test

theorem window_lower {i : ℕ} (hi : 1 ≤ i) : (9 : ℚ) ≤ Pick.rSq 1 17 i := by
  have le := Pick.base_le_r (n := 17) (s := 1) (by decide) one_pos hi
  have h : (3 : ℝ) ≤ Pick.r 1 17 i := by norm_num at le; linarith
  rw [← Rat.cast_le (K := ℝ),Pick.cast_rSq (s := 1) (by norm_num)]
  norm_num
  nlinarith

theorem has_threshold :
    ∃ D : ℚ, 0 < D ∧ (Projector.step (diagonal D) 1 17).cut.val = 16 := by
  let N := Pick.count 17
  let tests : Fin (N+1) → ℚ := fun i => 4 * Pick.rSq 1 17 i.val
  obtain ⟨b,hb⟩ := (Set.finite_range tests).bddAbove
  let D := |b|+2
  have pos : 0 < D := by unfold D; positivity
  refine ⟨D,pos,?_⟩
  let xs := Projector.squares (diagonal D)
  let i := Pick.choose xs 1 17
  have chosen := Pick.choose_min xs 1 (by decide : 0 < 17)
  have hi : i ≤ N := chosen.2.1
  have low : (9 : ℚ) ≤ Pick.rSq 1 17 i := window_lower chosen.1
  have test_bound (k : ℕ) (hk : k ≤ N) : 4 * Pick.rSq 1 17 k ≤ b := by
    apply hb
    exact ⟨⟨k,Nat.lt_succ_of_le hk⟩,rfl⟩
  have high := test_bound i hi
  have nonneg : ∀ j, 0 ≤ xs j := fun j => (sq_nonneg _).trans_eq (length_sq D j).symm
  change (Pick.scan xs 1 (Pick.rSq 1 17 i)).val = 16
  generalize Pick.rSq 1 17 i = R at low high ⊢
  rw [Pick.scan_eq_shortPrefix xs 1 _ nonneg (by linarith only [low]),
    ShortRank.shortPrefix,ShortRank.squaredPrefix_eq_iff]
  refine ⟨by decide,?_,?_⟩
  · intro j hj
    change Projector.squares (diagonal D) j ≤ _
    rw [length_sq,entry_eq,ite_eq_right (Nat.ne_of_lt hj)]
    push_cast
    split <;> linarith only [low]
  · intro lt
    change ¬ Projector.squares (diagonal D) ⟨16,lt⟩ ≤ _
    rw [length_sq,entry_eq,ite_eq_left rfl]
    push_cast
    have big : b < D^2 := by
      unfold D
      nlinarith only [le_abs_self b,abs_nonneg b,sq_nonneg |b|]
    linarith only [big,high]

/-- The complete reader pays exactly one auxiliary call on these data.
No choice of target can make the basis reduction premise true. -/
theorem positive_split (t : Fin 17 → ℚ) :
    ∃ A : Spec.Basis 17 17, LinearIndependent ℚ A.col ∧ ¬ Projector.Reduced A ∧
      GridSolve.allowed A 1 1 = true ∧ GridSolve.allowed A 2 1 = false ∧
      rank A 1 = 1 ∧ Payment A t 1 1 0 (backwards A 1) ∧
      (edges (backwards A 1)).length = 1 ∧
      ∀ e ∈ edges (backwards A 1), e.2.cols = 1 ∧ e.2.remaining = 0 := by
  obtain ⟨D,pos,cut⟩ := has_threshold
  let A := diagonal D
  obtain ⟨yes,r,no,pay⟩ := threshold (d := 1) cut one_pos t 0
  have rankEq : rank A 1 = 1 := r
  have len : (edges (backwards A 1)).length = 1 := by
    apply le_antisymm (pay.count.2.trans_eq rankEq)
    obtain ⟨rest,hd⟩ := List.head?_eq_some_iff.mp (initial pay.law)
    have tr := pay.law.trace
    rw [hd] at tr
    have remaining := (first_remaining A 1).trans rankEq
    cases rest with
    | nil =>
      obtain ⟨g,last,_,zero,_⟩ := tr.terminal
      have same : g = Spine.call (CVPBase.gsLengthSq A) 0 1 17 := (Option.some.inj last).symm
      rw [same,remaining] at zero
      contradiction
    | cons g gs =>
      have size := congrArg List.length hd
      rw [List.length_reverse,List.length_cons,List.length_cons] at size
      rw [SpineLaw.edges_length,size]
      omega
  refine ⟨A,independent pos,unreduced D,yes,no,rankEq,pay,len,?_⟩
  rintro ⟨f,g⟩ he
  obtain ⟨_,_,_,lo,drop,le,_⟩ := edge_rank pay.law yes he
  change g.cols = 1 ∧ g.remaining = 0
  have limit : g.cols ≤ 1 := le.trans_eq rankEq
  omega

end CVPRelease.SpineBudget.Boundary
