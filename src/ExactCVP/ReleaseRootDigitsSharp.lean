import ExactCVP.ReleaseRootDigitsAttained

/-!
# Attainment at a positive binary depth

At original parameter 1, the 21-column split 15+6 gives exactly 2^24
arrivals in a depth-24 tree. A large first column forces cut zero. The
all-ones matrix multiplies the first constant input coordinate by 14
and passes the six trailing coordinates unchanged. Thus a fixed instance
has outputs of unbounded magnitude as the supplied child varies.
-/

namespace CVPRelease.RootDigits.Witness

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.Parameters
open scoped Matrix
open Spec (Basis Coeff)

variable {m d r k n : ℕ}

/-- A singleton, empty-prefix chart has a unique possible reconstruction
even if its categorical attempt times out. -/
theorem singleton_mark (A : Basis m (15*d+r)) (hk : k ≤ 15*d+r) (cut : k = 0)
    (t : Fin m → ℚ) (Q : ℚ) (n i J : ℕ) (u : ℤ) :
    let reader := SeriesRows.prepare A hk t Q n i J [fun _ => u]
    ∀ M seed, reader.read M seed = Shear.applyT M J (fun _ => u) := by
  subst k
  let y : Coeff (15*d+r-0) := fun _ => u
  have pick (i : Fin [y].length) : [y].get i = y := by
    fin_cases i
    rfl
  have concat (z : Reverse.State 0) : ChartBasis.concat (15*d+r) z y = fun _ => u := by
    funext j
    exact ChartBasis.concat_of_le z y j (Nat.zero_le _)
  dsimp only [y] at pick concat
  unfold SeriesRows.prepare
  rw [dite_eq_left (show 0 < [y].length from Nat.zero_lt_succ _)]
  intro reader M seed
  simp only [reader, SeriesReader.reader, SeriesReader.indexed, IntegerTable.program,
    IntegerTable.onTape, RationalReader.input, ShearedLeaf.reconstruct, pick, concat]

/-- An independent but badly ordered diagonal basis. -/
def diagonal : Basis 21 (15*1+6) := fun i j =>
  if i = j then RationalChart.Exact.integer (if i.val = 0 then 1024 else 1)
  else RationalChart.Exact.zero

theorem independent : LinearIndependent ℚ diagonal.col := by
  rw [Fintype.linearIndependent_iff]
  intro c rel i
  have h := congrFun rel i
  simp [diagonal, RationalChart.Exact.integer_eq, RationalChart.Exact.zero_eq, mul_ite] at h
  split at h <;> simpa using h

theorem first_length : Projector.squares diagonal 0 = 1048576 := by
  have first : CVPBase.rationalGS diagonal 0 = Pi.single 0 1024 := by
    rw [ProjectionBits.rationalGS_eq_projectOff, Fin.val_zero, RationalChart.projectOff_zero]
    funext i
    by_cases e : i = 0
    · subst i
      norm_num [diagonal, RationalChart.Exact.integer_eq]
    · simp [Matrix.col_apply, diagonal, e, RationalChart.Exact.zero_eq]
  rw [Projector.squares_eq, CVPBase.gsLengthSq, first, single_dotProduct, Pi.single_eq_same]
  norm_num

theorem index_one (A : Basis m (15*d+r)) (Q : ℚ) : (Projector.step A Q 1).index = 1 := by
  obtain ⟨lo,hi⟩ := TotalWidth.index_bounds A Q (by decide : 0 < 1)
  exact le_antisymm (hi.trans (by decide)) lo

theorem cut_zero : (Projector.step diagonal 1 1).cut.val = 0 := by
  change (Pick.lowerCut (Projector.squares diagonal) 1 1 (Projector.step diagonal 1 1).index).val = 0
  rw [index_one, Pick.lowerCut, Pick.scan_eq_shortPrefix _ _ _
    (fun i => (Projector.squares_pos diagonal independent i).le) (by decide +kernel),
    ShortRank.shortPrefix, ShortRank.squaredPrefix_eq_iff]
  refine ⟨Nat.zero_le _, fun _ h => (Nat.not_lt_zero _ h).elim, ?_⟩
  intro h
  rw [Fin.mk_zero, first_length]
  decide +kernel

theorem depth_one (A : Basis m (15*1+6)) (Q : ℚ) : Forest.depth A Q 1 + 1 = 24 := by
  rw [Forest.depth, levels A Q (by decide), index_one]
  decide

theorem balanced (A : Basis m (15*1+6)) (Q : ℚ) :
    15*1+6-1+4*padding 1 = Forest.depth A Q 1 + 1 := by
  rw [depth_one, ← Regime.pad_eq]
  decide

/-- A genuine binary key. -/
def ones : Maps (15*1) 6 := fun _ _ => ⟨1, Nat.lt_succ_self 1⟩

/-- An actual supported singleton for the empty child, with positive
variance, positive original parameter and positive repetition count. -/
theorem vacant_hit (t : Fin 21 → ℚ) (a : ℕ) :
    [0] ∈ (Forest.forest diagonal t 1 RecPlan.fair 1 a 1 []).support :=
  attained (A := diagonal) (t := t) (xs := []) ones (fun _ => false) (balanced diagonal 1) a

/-- One attaining tape for each signed integer. In particular the scalar
width contribution from the child cannot be bounded by a constant. -/
theorem signed_hit (t : Fin 21 → ℚ) (a : ℕ) (u : ℤ) :
    let xs : Child diagonal 1 1 := [fun _ => u]
    let z := Shear.applyT ones 24 (fun _ => u)
    [z] ∈ (Forest.forest diagonal t 1 RecPlan.fair 1 a 1 xs).support ∧
      z 0 = 14*u ∧ z 15 = u ∧ Rows u.natAbs.size xs := by
  intro xs z
  have mark : (sampler diagonal t 1 1 xs).read ones (fun _ => false) = z := by
    have h := singleton_mark diagonal (Nat.le_of_lt_succ (Projector.step diagonal 1 1).cut.isLt)
      cut_zero t 1 1 (Projector.step diagonal 1 1).index (Forest.depth diagonal 1 1+1) u
      ones (fun _ => false)
    exact h.trans (congrArg (fun j => Shear.applyT ones j (fun _ => u)) (depth_one diagonal 1))
  have mem := attained (A := diagonal) (t := t) (xs := xs) ones (fun _ => false)
    (balanced diagonal 1) a
  rw [mark] at mem
  refine ⟨mem, ?_, ?_, ?_⟩
  · unfold z
    rw [Shear.applyT_eq]
    change (Shear.T ones 24 *ᵥ (fun _ => u)) ((0 : Fin (15*1)).castAdd 6) = _
    rw [Shear.mulVec_left, show CircleKeys.visits 1 24 0 = 3 by decide]
    change (2:ℤ)^3*u + (∑ _ : Fin 6, (1:ℤ)*u) = 14*u
    simp only [one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · unfold z
    rw [Shear.applyT_eq]
    exact Shear.mulVec_right ones 24 (fun _ => u) (0 : Fin 6)
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact fun _ => le_rfl

/-- At every positive magnitude length the input can be negative and
the first root coordinate can require three additional magnitude bits. -/
theorem sharp (t : Fin 21 → ℚ) (a k : ℕ) :
    let u := -((2:ℤ)^k)
    let xs : Child diagonal 1 1 := [fun _ => u]
    Rows (k+1) xs ∧ ∃ z, [z] ∈ (Forest.forest diagonal t 1 RecPlan.fair 1 a 1 xs).support ∧
      (z 15).natAbs.size = k+1 ∧ (z 0).natAbs.size = k+4 ∧ z 0 < 0 := by
  intro u xs
  obtain ⟨mem, left, right, rows⟩ := signed_hit t a u
  have hu : u.natAbs = 2^k := by simp [u, Int.natAbs_pow]
  rw [hu, Nat.size_pow] at rows
  refine ⟨rows, _, mem, by rw [right, hu, Nat.size_pow], ?_, ?_⟩
  · rw [left, Int.natAbs_mul, hu]
    change (14*2^k : ℕ).size = k+4
    apply le_antisymm
    · rw [Nat.size_le, pow_add, Nat.mul_comm 14]
      exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    · change k+3 < (14*2^k : ℕ).size
      rw [Nat.lt_size, pow_add, Nat.mul_comm 14]
      exact Nat.mul_le_mul_left _ (by decide)
  · rw [left]
    exact mul_neg_of_pos_of_neg (by decide) (neg_neg_of_pos (by positivity))

#print axioms diagonal
#print axioms ones
#print axioms singleton_mark
#print axioms independent
#print axioms first_length
#print axioms index_one
#print axioms depth_one
#print axioms balanced
#print axioms cut_zero
#print axioms vacant_hit
#print axioms signed_hit
#print axioms sharp

end CVPRelease.RootDigits.Witness
