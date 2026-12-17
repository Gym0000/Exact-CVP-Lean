import ExactCVP.ReleaseAffineGrowth
import ExactCVP.ReleaseSpineBits
import ExactCVP.ReleaseShortBits
import ExactCVP.ReleaseCenterBitsReachable
import ExactCVP.ReleaseCenterBitsBoundary

/-!
# Additive widths for the integer reverse sampler in a level chart

For `n = 15*d+r`, a suffix magnitude width `Y` and field width `H`,
`level_bounds` gives the following estimates on the actual finite sampler.

* Output magnitudes use at most `Y + n*(n+H+p+4) + 1` bits.
* Every reachable rational center uses at most
  `Y + (n^2 + 2*n*H + n*p + 5*n + 2*H + 2)` bits per magnitude.
* The reduced denominator alone uses at most `(n+1)*H` bits, on every
  state. It divides the product in `levelCenter_fraction`.
* `reachable_dot` and `reachable_partial` bound the unreduced integer
  operands and every reduced partial sum of that row.

The field estimates are inputs. They involve only Gram–Schmidt coordinates,
coefficients and positive squared widths. The arithmetic proof needs no
basis independence, scale comparison or success event. `levelChart_reachable`
identifies the same centers in a geometric chart when one is given.
-/

namespace CVPRelease.CenterBits

open CVP.BinaryFiber CVPBase RationalChart
open ScalarBounds (ratBits)
open IntegerReverse (program tapeBits before Reachable CenterWidth CoinBounds WindowBounds)

variable {m n k d r H Y p : ℕ}

/-- A whole-matrix field estimate supplies the smaller set of active fields. -/
theorem Fields.of_all {C : Spec.Basis m n} (hk : k ≤ n) {t : Fin m → ℚ} {q : Fin k → ℚ}
    (ht : ∀ i, Spine.Fits H (gsCoordinate C i t))
    (hc : ∀ i j, Spine.Fits H (gsCoeff C i j))
    (hq : ∀ i, 0 < q i) (hw : ∀ i, Spine.Fits H (q i)) :
    Fields C hk t q H :=
  ⟨fun i => ht (i.castLE hk), fun i j _ => hc (i.castLE hk) j, hq, hw⟩

/-- The chart's own tape reservation fits the supplied field budget, even
when the maximum is over no coordinates. -/
theorem widthBits_le {C : Spec.Basis m n} {hk : k ≤ n} {Q : ℚ}
    (hw : ∀ i, Spine.Fits H (widthSq C hk Q i)) : widthBits C hk Q ≤ H := by
  have bound (xs : List ℕ) (h : ∀ u ∈ xs, u ≤ H) : xs.foldr Nat.max 0 ≤ H := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons u xs ih =>
      rw [List.foldr_cons]
      exact max_le (h u List.mem_cons_self)
        (ih fun v hv => h v (List.mem_cons_of_mem _ hv))
  apply bound
  intro u hu
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  exact fits_iff.mp (hw i)

variable {A : Spec.Basis m (15*d+r)} {M : Maps (15*d) r} {J : ℕ}
    {hk : k ≤ 15*d+r} {t : Fin m → ℚ} {Q : ℚ} {y : Fin (15*d+r-k) → ℤ}

/-- The canonical denominator has a uniform bound independent of the
integers in either block. No reachability assumption is needed. -/
theorem levelCenter_den_size {q : Fin k → ℚ} (h : Fields (levelMatrix A M J) hk t q H)
    (y : Fin (15*d+r-k) → ℤ) (i : Fin k) (v : Fin k → ℤ) :
    (levelCenter A M J hk t y i v).den.size ≤ (15*d+r+1) * H := by
  have hd := (levelCenter_fraction A M J hk t y i v).2
  exact (Nat.size_le_size (Nat.le_of_dvd (dotDen_pos ..) hd)).trans
    (dotDen_size (h.coordinate i) (h.row i))

/-- Reassembling the sampled prefix and the old suffix costs just the
output increment. The center and series register budgets do not enter it. -/
theorem output_concat {q : Fin k → ℚ} {w : ℕ} (h : Fields (levelMatrix A M J) hk t q H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p) (hw : ∀ i, ratBits (q i) ≤ w)
    (x : Scalar.Tape (tapeBits k w p)) (j : Fin (15*d+r)) :
    let z := program w p q (levelCenter A M J hk t y) x
    (ChartBasis.concat (15*d+r) z y j).natAbs.size ≤ Y + outputGrowth (15*d+r) H p :=
  concat_size (output_size_of_reservation h hy hp hw x)
    (fun l => (hy l).trans (Nat.le_add_right _ _)) j

/-- Main arithmetic result using the field budget as the tape reservation.
It covers all tapes, all reachable windows and the integer coin used for
every emitted coordinate, including the mode on exhaustion. -/
theorem level_bounds
    (ht : ∀ i, Spine.Fits H (gsCoordinate (levelMatrix A M J) i t))
    (hc : ∀ i j, Spine.Fits H (gsCoeff (levelMatrix A M J) i j))
    (hq : ∀ i, 0 < levelWidthSq A M J hk Q i)
    (hw : ∀ i, Spine.Fits H (levelWidthSq A M J hk Q i))
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p) :
    let q := levelWidthSq A M J hk Q
    let c := levelCenter A M J hk t y
    let U := Y + centerGrowth (15*d+r) H p
    CenterWidth p q c U ∧
      (∀ i v, (c i v).den.size ≤ (15*d+r+1) * H) ∧
      (∀ i v, Reachable p q c i v → WindowBounds (q i) (c i v) U p) ∧
      ∀ x : Scalar.Tape (tapeBits k H p),
        let z := program H p q c x
        ∀ i, (z i).natAbs.size ≤ Y + outputGrowth (15*d+r) H p ∧
          ratBits (c i (before i z)) ≤ U ∧ CoinBounds (q i) (c i (before i z)) U p (z i) := by
  intro q c U
  have h := Fields.of_all hk ht hc hq hw
  have bound : CenterWidth p q c U := centerWidth h hy hp
  refine ⟨bound, levelCenter_den_size h y, fun _ _ => reachable_window h hy hp, ?_⟩
  intro x z i
  have hv := (IntegerReverse.reachable_iff hq h.reservation hp c i (before i z)).mpr ⟨x, rfl⟩
  exact ⟨output_size h hy hp x i, bound i _ hv, program_bounds h hy hp x i⟩

/-- The same estimates with the reservation computed from the actual
squared widths. No externally chosen tape-width inequality is required. -/
theorem computed_bounds
    (h : Fields (levelMatrix A M J) hk t (levelWidthSq A M J hk Q) H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p) :
    let q := levelWidthSq A M J hk Q
    let c := levelCenter A M J hk t y
    let w := widthBits (levelMatrix A M J) hk Q
    let U := Y + centerGrowth (15*d+r) H p
    w ≤ H ∧ ∀ x : Scalar.Tape (tapeBits k w p),
      let z := program w p q c x
      ∀ i, (z i).natAbs.size ≤ Y + outputGrowth (15*d+r) H p ∧
        ratBits (c i (before i z)) ≤ U ∧ CoinBounds (q i) (c i (before i z)) U p (z i) := by
  intro q c w U
  have hw : ∀ i, ratBits (q i) ≤ w := le_widthBits _ hk Q
  have hwH : w ≤ H := widthBits_le h.width
  have hwU : w ≤ U := hwH.trans (field_le_center ..)
  have bound : CenterWidth p q c U := centerWidth h hy hp
  refine ⟨hwH, fun x i => ⟨output_size_of_reservation h hy hp hw x i, ?_, ?_⟩⟩
  · exact bound i _ ((IntegerReverse.reachable_iff h.positive hw hp c i _).mpr ⟨x, rfl⟩)
  · simpa only [max_eq_right hwU] using
      IntegerReverse.program_bounds h.positive hw hp bound x i

/-- In a geometric level chart, the real prefix center at each reachable
state is the cast of the bounded rational, with positivity supplied by
linear independence and the positive scale square. -/
theorem levelChart_reachable (hA : LinearIndependent ℚ A.col) (hcut : 15*d ≤ k) (hQ : 0 < Q)
    (ht : ∀ i, Spine.Fits H (gsCoordinate (levelMatrix A M J) i t))
    (hc : ∀ i j, Spine.Fits H (gsCoeff (levelMatrix A M J) i j))
    (hw : ∀ i, Spine.Fits H (levelWidthSq A M J hk Q i))
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p)
    {i : Fin k} {v : Fin k → ℤ}
    (hv : Reachable p (levelWidthSq A M J hk Q) (levelCenter A M J hk t y) i v) :
    GPVChart.prefixCenter (levelChart A M J hA hk hcut) (euclideanEmbedding t)
      (suffix A hA hk y) i v = (levelCenter A M J hk t y i v : ℝ) ∧
    ratBits (levelCenter A M J hk t y i v) ≤ Y + centerGrowth (15*d+r) H p := by
  have h := Fields.of_all hk ht hc (levelWidthSq_pos A M J hA hk hQ) hw
  exact ⟨levelChart_prefixCenter A M J hA hk hcut t y i v, reachable_center h hy hp hv⟩

-- Computations used by the level and by the common-denominator evaluation.
#print axioms IntegerReverse.program
#print axioms IntegerReverse.tapeBits
#print axioms levelMatrix
#print axioms levelCenter
#print axioms levelWidthSq
#print axioms widthBits
#print axioms outputGrowth
#print axioms dotGrowth
#print axioms centerGrowth
#print axioms dotDen
#print axioms dotNum
#print axioms laterRow

-- Arithmetic, reachability and the two tape reservations.
#print axioms Fields.of_all
#print axioms widthBits_le
#print axioms levelCenter_den_size
#print axioms output_concat
#print axioms output_size
#print axioms reachable_dot
#print axioms reachable_partial
#print axioms reachable_center
#print axioms centerWidth
#print axioms program_bounds
#print axioms level_bounds
#print axioms computed_bounds
#print axioms levelChart_reachable
#print axioms empty_cut
#print axioms window_edges
#print axioms cancellation
#print axioms exhausted

end CVPRelease.CenterBits
