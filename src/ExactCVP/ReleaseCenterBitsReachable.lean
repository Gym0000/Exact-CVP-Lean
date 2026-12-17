import ExactCVP.ReleaseCenterBitsDot

/-!
# Reachable histories of the integer reverse sampler

First recover a tape witnessing reachability. The output estimate bounds the
entire history, including the coordinates beyond the cut after concatenation.
Only then evaluate the triangular affine formula for the requested row.
The resulting rational width is never used as the next integer input width.
-/

namespace CVPRelease.CenterBits

open CVP.BinaryFiber CVPBase RationalChart
open ScalarBounds (ratBits)
open IntegerReverse (Reachable CenterWidth program tapeBits before)

variable {m n k H Y U p : ℕ}

/-- Additional bits for any reachable center at one level. -/
def centerGrowth (n H p : ℕ) : ℕ := outputGrowth n H p + dotGrowth n H

theorem centerGrowth_eq (n H p : ℕ) :
    centerGrowth n H p = n^2 + 2*n*H + n*p + 5*n + 2*H + 2 := by
  unfold centerGrowth outputGrowth dotGrowth
  ring

theorem field_le_center (n H p Y : ℕ) : H ≤ Y + centerGrowth n H p := by
  unfold centerGrowth dotGrowth
  omega

/-- Erase the inactive columns before constructing the denominator. -/
def laterRow (i : Fin n) (f : Fin n → ℚ) (j : Fin n) : ℚ :=
  if i.val < j.val then f j else Exact.zero

theorem Fields.row {C : Spec.Basis m n} {hk : k ≤ n} {t : Fin m → ℚ} {q : Fin k → ℚ}
    (h : Fields C hk t q H) (i : Fin k) (j : Fin n) :
    Spine.Fits H (laterRow (i.castLE hk) (gsCoeff C (i.castLE hk)) j) := by
  unfold laterRow
  split
  · exact h.coefficient i j ‹_›
  · have hH := (ScalarBounds.ratBits_pos (q i)).trans_le (h.reservation i)
    rw [Exact.zero_eq, fits_iff]
    exact (show ratBits 0 ≤ 1 by decide).trans hH

theorem concat_size {z : Fin k → ℤ} {y : Fin (n-k) → ℤ}
    (hz : ∀ j, (z j).natAbs.size ≤ U) (hy : ∀ j, (y j).natAbs.size ≤ U)
    (j : Fin n) : (ChartBasis.concat n z y j).natAbs.size ≤ U := by
  unfold ChartBasis.concat
  split
  · exact hz _
  · exact hy _

variable {d r : ℕ} {A : Spec.Basis m (15*d+r)} {M : Maps (15*d) r} {J : ℕ}
    {hk : k ≤ 15*d+r} {t : Fin m → ℚ} {y : Fin (15*d+r-k) → ℤ} {q : Fin k → ℚ}

section Row

variable (A M J hk t y) (i : Fin k) (v : Fin k → ℤ)

theorem levelCenter_dot :
    let C := levelMatrix A M J
    let l := i.castLE hk
    let x := ChartBasis.concat (15*d+r) v y
    levelCenter A M J hk t y i v =
      gsCoordinate C l t - ∑ j, (x j : ℚ) * laterRow l (gsCoeff C l) j := by
  intro C l x
  rw [levelCenter_later, CVP.SmallRank.later]
  refine congrArg (gsCoordinate C l t - ·) (Finset.sum_congr rfl fun j _ => ?_)
  simp only [laterRow, Exact.zero_eq, Fin.lt_def, mul_ite, mul_zero]
  rfl

/-- The common fraction represents the actual level center on every state.
Its denominator works simultaneously for all histories and all old suffixes. -/
theorem levelCenter_fraction :
    let C := levelMatrix A M J
    let l := i.castLE hk
    let a := gsCoordinate C l t
    let f := laterRow l (gsCoeff C l)
    let D := dotDen a f
    let x := ChartBasis.concat (15*d+r) v y
    levelCenter A M J hk t y i v = (dotNum D a f x : ℚ) / D ∧
      (levelCenter A M J hk t y i v).den ∣ D := by
  intro C l a f D x
  rw [levelCenter_dot]
  exact ⟨dot_eq a f x, dot_den_dvd a f x⟩

end Row

section Reach

variable (h : Fields (levelMatrix A M J) hk t q H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p)

include h hy hp

/-- A positive-mass history is the zero-filled strict suffix of an actual
output. No assumption about the value of its center is used here. -/
theorem reachable_size {i : Fin k} {v : Fin k → ℤ}
    (hv : Reachable p q (levelCenter A M J hk t y) i v) (j : Fin k) :
    (v j).natAbs.size ≤ Y + outputGrowth (15*d+r) H p := by
  obtain ⟨x, rfl⟩ := (IntegerReverse.reachable_iff h.positive h.reservation hp _ i v).mp hv
  rw [before]
  split
  · exact output_size h hy hp x j
  · simp

/-- All integer operands of the triangular dot, including partial sums
before any cancellation, at a reachable history. -/
theorem reachable_dot {i : Fin k} {v : Fin k → ℤ}
    (hv : Reachable p q (levelCenter A M J hk t y) i v) :
    let C := levelMatrix A M J
    let l := i.castLE hk
    DotBounds (gsCoordinate C l t) (laterRow l (gsCoeff C l))
      (ChartBasis.concat (15*d+r) v y) H (Y + outputGrowth (15*d+r) H p) := by
  apply dot_bounds (h.coordinate i) (h.row i)
  exact concat_size (reachable_size h hy hp hv) fun j => (hy j).trans (Nat.le_add_right _ _)

/-- Every partial sum of the later-coordinate correction fits, regardless
of summation order. One carry bit remains for subtracting it from the offset. -/
theorem reachable_partial {i : Fin k} {v : Fin k → ℤ}
    (hv : Reachable p q (levelCenter A M J hk t y) i v) (s : Finset (Fin (15*d+r))) :
    let C := levelMatrix A M J
    let l := i.castLE hk
    let x := ChartBasis.concat (15*d+r) v y
    ratBits (∑ j ∈ s, (x j : ℚ) * laterRow l (gsCoeff C l) j) + 1 ≤
      Y + centerGrowth (15*d+r) H p := by
  have hs : s.card ≤ 15*d+r := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
  refine (Nat.succ_le_succ ((reachable_dot h hy hp hv).partial_ratBits s)).trans ?_
  unfold centerGrowth dotGrowth
  omega

/-- The additive estimate for the reduced numerator and denominator. -/
theorem reachable_center {i : Fin k} {v : Fin k → ℤ}
    (hv : Reachable p q (levelCenter A M J hk t y) i v) :
    ratBits (levelCenter A M J hk t y i v) ≤ Y + centerGrowth (15*d+r) H p := by
  rw [levelCenter_dot, centerGrowth, ← Nat.add_assoc]
  exact (reachable_dot h hy hp hv).ratBits_le

/-- Discharge the support condition of the reverse arithmetic theorems. -/
theorem centerWidth :
    CenterWidth p q (levelCenter A M J hk t y) (Y + centerGrowth (15*d+r) H p) :=
  fun _ _ hv => reachable_center h hy hp hv

/-- The entire proposal window at a reachable state, including rejected
candidates, endpoints, and the exhaustion fallback. -/
theorem reachable_window {i : Fin k} {v : Fin k → ℤ}
    (hv : Reachable p q (levelCenter A M J hk t y) i v) :
    IntegerReverse.WindowBounds (q i) (levelCenter A M J hk t y i v)
      (Y + centerGrowth (15*d+r) H p) p := by
  simpa only [max_eq_right (field_le_center (15*d+r) H p Y)] using
    IntegerReverse.reachable_bounds h.positive h.reservation hp (centerWidth h hy hp) hv

/-- The integer series coin at the output of the actual program. -/
theorem program_bounds (x : Scalar.Tape (tapeBits k H p)) (i : Fin k) :
    let c := levelCenter A M J hk t y
    let z := program H p q c x
    IntegerReverse.CoinBounds (q i) (c i (before i z))
      (Y + centerGrowth (15*d+r) H p) p (z i) := by
  simpa only [max_eq_right (field_le_center (15*d+r) H p Y)] using
    IntegerReverse.program_bounds h.positive h.reservation hp (centerWidth h hy hp) x i

end Reach

#print axioms centerGrowth
#print axioms laterRow
#print axioms centerGrowth_eq
#print axioms levelCenter_fraction
#print axioms reachable_size
#print axioms reachable_dot
#print axioms reachable_partial
#print axioms reachable_center
#print axioms centerWidth
#print axioms reachable_window
#print axioms program_bounds

end CVPRelease.CenterBits
