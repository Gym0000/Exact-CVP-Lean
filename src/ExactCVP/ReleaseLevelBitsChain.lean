import ExactCVP.ReleaseLevelBitsBounds

/-!
# Reuse under successive projected suffixes

The projection invariant is initialized on the original input. Each cut
preserves its width parameter. On the way back, a draw changes the bound
`Y + i * chainGrowth` to `Y + (i+1) * chainGrowth`. In particular, neither
the field polynomial nor the projection polynomial is iterated.
-/

namespace CVPRelease.LevelBits

open CVP.BinaryFiber RationalChart Spine
open ScalarBounds (ratBits)

variable {p n N d m k W V J L s S Y i : ℕ}

/-- A current rectangular input with the original rank and width caps.
The target is kept in the original ambient coordinates. -/
structure ChainInput (N W : ℕ) (A : Spec.Basis p n) (t : Fin p → ℚ) : Prop where
  cols : n ≤ N
  independent : LinearIndependent ℚ A.col
  projections : ProjectionBits.Bounds (ProjectionBits.poly p N W) A t

section Cuts

variable {A : Spec.Basis p n} {t : Fin p → ℚ}

/-- Pay for all projections once. -/
theorem ChainInput.start (hA : LinearIndependent ℚ A.col) (ha : ∀ r j, Fits W (A r j))
    (ht : ∀ r, Fits W (t r)) : ChainInput n W A t :=
  ⟨le_rfl, hA, ProjectionBits.bounds hA ha ht⟩

/-- Any further cut, including the full cut, keeps exactly the same caps. -/
theorem ChainInput.suffix (h : ChainInput N W A t) (hk : k ≤ n) :
    ChainInput N W (ProjectionBits.suffixBasis A hk) (projectOff A k t) :=
  ⟨(Nat.sub_le ..).trans h.cols, ProjectionBits.suffix_independent hk h.independent,
    h.projections.suffix hk⟩

/-- Express the remaining column count in the form required by a binary level. -/
theorem ChainInput.cast (h : ChainInput N W A t) {l : ℕ} (e : n = l) :
    ChainInput N W (e ▸ A : Spec.Basis p l) t := by
  subst l
  exact h

end Cuts

/-- Uniform increment when every variance fits `V`, level indices are at
most `L`, and precisions are at most `S`. -/
def chainGrowth (p N W V L S : ℕ) : ℕ :=
  growth p N (ProjectionBits.poly p N W) V L S

theorem chainGrowth_le (p N W V L S : ℕ) :
    chainGrowth p N W V L S ≤ 64 * (p + N + (p + N + W + 2)^4 + V + L + S + 1)^7 := by
  refine (growth_le_seventh p N (ProjectionBits.poly p N W) V L S).trans ?_
  have h := ProjectionBits.poly_le_fourth p N W
  gcongr

theorem growth_mono (hn : n ≤ N) (hj : J ≤ L) (hs : s ≤ S) :
    growth p n W V J s ≤ growth p N W V L S := by
  have hh : H p n W V J ≤ H p N W V L := H_mono le_rfl hn le_rfl le_rfl hj
  rw [growth_eq, growth_eq]
  gcongr

/-- Propagate a suffix bound through one actual level of a chain.
The result on the reconstructed coefficients has precisely the form
needed for the next incoming suffix, starting with `i = 0`. -/
theorem ChainInput.step {B : Spec.Basis p (15*d+m)} {t : Fin p → ℚ} {Q : ℚ}
    (h : ChainInput N W B t) (hQ : 0 < Q) (hV : Fits V Q)
    (M : Maps (15*d) m) (hj : J ≤ L) (hk : k ≤ 15*d+m)
    (hs : 1 ≤ s) (hs' : s ≤ S) (y : Fin (15*d+m-k) → ℤ)
    (hy : ∀ j, (y j).natAbs.size ≤ Y + i * chainGrowth p N W V L S) :
    let b := H p N (ProjectionBits.poly p N W) V L
    let w := RationalReader.width B hk J Q
    let q := levelWidthSq B M J hk Q
    let c := levelCenter B M J hk t y
    let U := Y + (i+1) * chainGrowth p N W V L S
    let bounded := fun z : Reverse.State k =>
      (∀ l, (z l).natAbs.size ≤ U) ∧
      (∀ l, ratBits (c l (Reverse.before l z)) ≤ U) ∧
      ∀ j, (Shear.applyT M J (ChartBasis.concat (15*d+m) z y) j).natAbs.size ≤ U
    CenterBits.Fields (levelMatrix B M J) hk t q b ∧ w ≤ b ∧
      ∀ x : Scalar.Tape (Reverse.tapeBits k w s),
        bounded (IntegerReverse.program w s q c x) ∧ bounded (Reverse.program w s q c x) := by
  intro b w q c U bounded
  let P := ProjectionBits.poly p N W
  let g := chainGrowth p N W V L S
  obtain ⟨hb, ht⟩ := h.projections.inputs
  have cert := level_bounds h.independent hb ht hQ hV M J hk hy hs
  have hle : H p (15*d+m) P V J ≤ b := H_mono le_rfl h.cols le_rfl le_rfl hj
  have hU : Y + i * g + growth p (15*d+m) P V J s ≤ U := by
    unfold U
    rw [Nat.succ_mul i, ← Nat.add_assoc]
    exact Nat.add_le_add_left (growth_mono h.cols hj hs') _
  have bound {z : Reverse.State k}
      (hz : DrawBounds M J q c y z (H p (15*d+m) P V J) (Y + i * g) s) : bounded z := by
    obtain ⟨ho, hc, hl⟩ := hz.polynomial
    exact ⟨fun l => (ho l).trans hU, fun l => (hc l).trans hU, fun j => (hl j).trans hU⟩
  exact ⟨CenterBits.Fields.of_all hk (fun l => (cert.coordinate l).mono hle)
    (fun l j => (cert.coefficient l j).mono hle) cert.fields.positive
    (fun l => (cert.fields.width l).mono hle), cert.width.trans hle,
    fun x => ⟨bound (cert.draw x).1, bound (cert.draw x).2⟩⟩

end CVPRelease.LevelBits
