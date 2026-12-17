import ExactCVP.ReleaseCenterBitsReachable

/-!
# Boundary checks for additive center widths

The empty cut needs no field or positivity hypothesis. In the nonempty
example both calls exhaust every trial, and the value returned by the
right-hand call changes the center of the left-hand call.
-/

namespace CVPRelease.CenterBits

open CVP.BinaryFiber CVPBase RationalChart GDD.Sampling
open IntegerReverse (program tapeBits before Reachable timeoutAt)
open ScalarBounds (ratBits)

/-- Zero draws use zero bits. Even a zero field budget and a zero center
budget suffice here, including for a matrix with no rows or columns. -/
theorem empty_cut {m d r : ℕ} (A : Spec.Basis m (15*d+r)) (M : Maps (15*d) r)
    (J p : ℕ) (t : Fin m → ℚ) (Q : ℚ) (y : Fin (15*d+r-0) → ℤ) :
    let hk := Nat.zero_le (15*d+r)
    let q := levelWidthSq A M J hk Q
    let c := levelCenter A M J hk t y
    Fields (levelMatrix A M J) hk t q 0 ∧ widthBits (levelMatrix A M J) hk Q = 0 ∧
      tapeBits 0 0 p = 0 ∧ (∀ x, program 0 p q c x = fun _ => 0) ∧
      IntegerReverse.CenterWidth p q c 0 := by
  intro hk q c
  have e := IntegerReverse.empty 0 p q c
  refine ⟨?_, rfl, e.1, e.2.1, fun i => Fin.elim0 i⟩
  constructor <;> intro i <;> exact Fin.elim0 i

/-- At the minimum precision the tail parameter is four. The rounded
width is one below unit scale and jumps from two to four just past `q = 4`. -/
theorem window_edges :
    let radius := fun q : ℚ => scalarRadius (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ 1))
    radius ⟨1, 4, by decide, by decide⟩ = 16 ∧ radius 4 = 32 ∧ radius 5 = 64 := by
  dsimp only
  rw [ScalarBounds.scalarBudgetT_eq,
    ← ScalarBounds.width_eq (q := ⟨1, 4, by decide, by decide⟩) (by decide),
    ← ScalarBounds.width_eq (q := 4) (by decide), ← ScalarBounds.width_eq (q := 5) (by decide)]
  decide

/-- A negative offset, two different denominators and opposite signs.
The unreduced numerator and denominator have a common factor of six. -/
theorem cancellation :
    let a : ℚ := ⟨-1, 2, by decide, by decide⟩
    let f : Fin 2 → ℚ := ![⟨1, 3, by decide, by decide⟩, ⟨-1, 4, by decide, by decide⟩]
    let x : Fin 2 → ℤ := ![-3, 1]
    dotDen a f = 24 ∧ dotNum (dotDen a f) a f x = 18 ∧
      a - (∑ j, (x j : ℚ) * f j) = 3 / 4 := by
  intro a f x
  have hd : dotDen a f = 24 := by decide
  have hn : dotNum (dotDen a f) a f x = 18 := by decide
  refine ⟨hd, hn, ?_⟩
  rw [dot_eq, hn, hd]
  norm_num

/-- Upper bidiagonal basis. Its Gram–Schmidt vectors are the unit vectors. -/
def testBasis : Spec.Basis 3 (15*0+3) := fun i j =>
  if i.val = j.val ∨ i.val + 1 = j.val then Exact.integer 1 else Exact.zero

def testKey : Maps (15*0) 3 := fun _ _ => (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2)

def testWidths : Fin 2 → ℚ :=
  levelWidthSq testBasis testKey 0 (by decide : 2 ≤ 15*0+3) (Exact.integer 1)

def testCenter (u : ℤ) : Fin 2 → (Fin 2 → ℤ) → ℚ :=
  levelCenter testBasis testKey 0 (by decide : 2 ≤ 15*0+3)
    (fun _ => Exact.zero) (fun _ => u)

private theorem test_widths (i : Fin 2) : testWidths i = 1 := by
  fin_cases i <;> decide

private theorem test_coeff (i j : Fin (15*0+3)) :
    gsCoeff (levelMatrix testBasis testKey 0) i j =
      if i.val = j.val ∨ i.val + 1 = j.val then 1 else 0 := by
  let C := levelMatrix testBasis testKey 0
  have he : gsCoeff C i j =
      Exact.div (Exact.dot (Exact.gs C i) (C.col j)) (Exact.lengthSq C i) := by
    rw [Exact.div_eq, Exact.dot_eq, Exact.gs_eq, Exact.lengthSq_eq]
    rfl
  rw [he]
  fin_cases i <;> fin_cases j <;> decide

private theorem test_fields :
    Fields (levelMatrix testBasis testKey 0) (by decide : 2 ≤ 15*0+3)
      (fun _ => Exact.zero) testWidths 1 := by
  constructor
  · intro i
    simp only [Exact.zero_eq, gsCoordinate, dotProduct, mul_zero, Finset.sum_const_zero, zero_div]
    rw [fits_iff]
    decide
  · intro i j _
    rw [test_coeff, fits_iff]
    split <;> decide
  · intro i
    rw [test_widths]
    exact zero_lt_one
  · intro i
    rw [test_widths, fits_iff]
    decide

private theorem test_centers (u : ℤ) (i : Fin 2) :
    testCenter u i (before i ![u,-u]) = ((![u,-u] i : ℤ) : ℚ) := by
  rw [testCenter, levelCenter_later, CVP.SmallRank.later]
  simp only [test_coeff, Exact.zero_eq, gsCoordinate, dotProduct, mul_zero,
    Finset.sum_const_zero, zero_div]
  fin_cases i <;> simp [Fin.sum_univ_succ, before, ChartBasis.concat]

/-- For an arbitrary signed suffix the all-ones tape exhausts both calls.
Coordinate 1 returns `-u`, so the center at coordinate 0 is `u`.
Each of these reachable centers needs at least the suffix magnitude width. -/
theorem exhausted (u : ℤ) {p : ℕ} (hp : 1 ≤ p) :
    let x : Scalar.Tape (tapeBits 2 1 p) := fun _ => true
    let c := testCenter u
    let z := program 1 p testWidths c x
    z = ![u,-u] ∧ IntegerReverse.CenterWidth p testWidths c
      (u.natAbs.size + centerGrowth 3 1 p) ∧
    ∀ i, timeoutAt 1 p testWidths c x i = true ∧
      Reachable p testWidths c i (before i z) ∧ u.natAbs.size ≤ ratBits (c i (before i z)) := by
  intro x c z
  have ones (i : Fin 2) := IntegerReverse.integer_ones (test_fields.positive i)
    (test_fields.reservation i) hp (![u,-u] i)
  have he : z = ![u,-u] := by
    apply (IntegerReverse.program_eq_iff 1 p testWidths c x _).mpr
    intro i
    rw [show c i (before i ![u,-u]) = _ from test_centers u i]
    exact (congrArg Prod.snd (ones i).2).symm
  have hc := centerWidth test_fields (y := fun _ => u) (Y := u.natAbs.size)
    (fun _ => le_rfl) hp
  refine ⟨he, hc, fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [timeoutAt, (show program 1 p testWidths c x = _ from he),
      show c i (before i ![u,-u]) = _ from test_centers u i]
    exact (IntegerReverse.timedOut_iff (test_fields.positive i) _ _ _).mpr (ones i).1
  · exact (IntegerReverse.reachable_iff test_fields.positive test_fields.reservation hp c i _).mpr
      ⟨x, rfl⟩
  · rw [he, show c i (before i ![u,-u]) = _ from test_centers u i]
    have hb := (ScalarBounds.ratBits_le.mp (le_refl (ratBits ((![u,-u] i : ℤ) : ℚ)))).1
    rw [Rat.num_intCast] at hb
    have ha : (![u,-u] i).natAbs = u.natAbs := by
      fin_cases i
      · rfl
      · exact Int.natAbs_neg u
    rwa [ha] at hb

#print axioms testBasis
#print axioms testKey
#print axioms testWidths
#print axioms testCenter
#print axioms empty_cut
#print axioms window_edges
#print axioms cancellation
#print axioms exhausted

end CVPRelease.CenterBits
