import ExactCVP.ReleaseSpineTrace

/-!
# Exact projections in the original column order

Each frame addresses a single suffix of the original basis. Consecutive
frames also agree with projection of the current basis, column for column.
All rank statements here hold at every budget, including zero.
-/

namespace CVPRelease.Spine

open CVP.FlagBasis CVP.GaussianMass CVP.RankGap
open CVP.ParityMass.Discrete (rank)
open Pick ShortRank

variable {m n p : ℕ} {f g : Frame m} {xs : Fin m → ℚ} {v : ℚ}

private theorem step_congr {ys : Fin m → ℚ} {zs : Fin p → ℚ}
    (h : m = p) (he : ∀ j, ys j = zs (Fin.cast h j)) (u : ℚ) (n : ℕ) :
    (Next.step ys u n).index = (Next.step zs u n).index ∧
    (Next.step ys u n).cut.val = (Next.step zs u n).cut.val ∧
    (Next.step ys u n).variance = (Next.step zs u n).variance := by
  subst p
  have : ys = zs := funext he
  rw [this]
  exact ⟨rfl, rfl, rfl⟩

/-- Running on the local tail gives all three fields of the next recorded
result, using the original budget even if the rank has decreased. -/
theorem Follows.step_eq (h : Follows f g) (hc : Context xs n g) :
    let z := Next.step (suffixData (f.data xs) f.cut) g.variance n
    g.result.index = z.index ∧ g.cut = z.cut.val ∧ g.result.variance = z.variance := by
  unfold Frame.cut
  rw [hc.computed]
  exact step_congr (h.cols.trans f.remaining_eq) (h.data_eq xs) _ _

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)

namespace Frame

/-- Actual lattice at the beginning of the call. -/
def source (f : Frame m) : AddSubgroup E := projectedGroup L (flag B f.start)

/-- Basis used at the beginning of the call. -/
def basis (f : Frame m) : (Fin f.cols → ℝ) →ₗ[ℝ] E := suffix B f.start

/-- Actual image of the original lattice after this call. -/
def image (f : Frame m) : AddSubgroup E := projectedGroup L (flag B f.finish)

theorem image_eq (f : Frame m) (hB : Function.Injective B) (ha : f.start ≤ m) :
    projectedGroup (f.source L B) (flag (f.basis B) f.cut) = f.image L B :=
  Next.projected_suffix L B hB (f.finish_le ha)

theorem ranks (f : Frame m) (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (ha : f.start ≤ m) :
    rank (f.source L B) = f.cols ∧ rank (f.image L B) = f.remaining := by
  let _ := discrete_of_basis L B hB hL
  exact ⟨rank_projected_flag L B hB hL ha, rank_projected_flag L B hB hL (f.finish_le ha)⟩

theorem source_first (xs : Fin m → ℚ) (v : ℚ) (n : ℕ) :
    (call xs 0 v n).source L B = L := by
  apply SetLike.coe_injective
  change (projectedGroup L (flag B 0) : Set E) = _
  rw [coe_projectedGroup]
  simp [projected, flag, Submodule.starProjection_top]

theorem basis_first (xs : Fin m → ℚ) (v : ℚ) (n : ℕ) :
    (call xs 0 v n).basis B = B := by
  change suffix B 0 = B
  apply LinearMap.ext
  intro x
  have he : x ∘ offset 0 = x := by
    funext j
    exact congrArg x (Fin.ext (Nat.zero_add j.val))
  have h := Next.suffix_apply B 0 x
  rw [he] at h
  simpa [flag, Submodule.starProjection_top] using h

end Frame

theorem Follows.source_eq (h : Follows f g) : g.source L B = f.image L B := by
  rw [Frame.source, h.start, Frame.image]

/-- Two successive projections and a single cumulative projection produce
the same ordered basis, including the case of an empty output array. -/
theorem Follows.column_eq (h : Follows f g) (hB : Function.Injective B)
    (ha : f.start ≤ m) (j : Fin g.cols) :
    column (g.basis B) j =
      column (suffix (f.basis B) f.cut) (Fin.cast (h.cols.trans f.remaining_eq) j) := by
  let b := Fin.cast (h.cols.trans f.remaining_eq) j
  have he : offset g.start j = offset f.start (offset f.cut b) := by
    apply Fin.ext
    change g.start + j.val = f.start + (f.cut + j.val)
    rw [h.start, Frame.finish, Nat.add_assoc]
  change column (suffix B g.start) j = column (suffix (suffix B f.start) f.cut) b
  erw [column_suffix B g.start j, column_suffix (suffix B f.start) f.cut b, column_suffix,
    Next.project_suffix B hB (f.finish_le ha), he]
  rw [h.start]
  rfl

/-- The original lattice and every actual projected lattice have the
stated integral ranks, in strict order after the first projection. -/
theorem Trace.rank_descent {fs : List (Frame m)} (h : Trace xs n fs)
    (hB : Function.Injective B) (hL : (L : Set E) = lattice B) :
    fs.Pairwise (fun f g => rank (g.image L B) < rank (f.image L B)) := by
  refine h.descent.imp_of_mem fun {f g} hf hg hlt => ?_
  rw [(g.ranks L B hB hL (h.context g hg).bounded).2,
    (f.ranks L B hB hL (h.context f hf).bounded).2]
  exact hlt

/-- The initial lower log-ratio bound pays for every image, including
the first. The saving is measured against the original number of columns. -/
theorem rank_saving (hm : m ≤ n) (hB : Function.Injective B)
    (hL : (L : Set E) = lattice B) (hHKZ : TwoHKZ L B)
    (hx : ∀ j, (xs j : ℝ) = gsSquared B j) (hv : 0 < v)
    (d : ℕ) (hd : 16 * (d : ℝ) ≤ logRatio L (Real.sqrt v)) :
    16 * d ≤ k B ((n : ℝ) * Real.sqrt v) ∧
      ∀ f ∈ plan xs v n, 16 * d ≤ f.finish ∧ rank (f.image L B) + 16 * d ≤ m := by
  obtain ⟨_, _, _, _, _, hinit⟩ := Next.chosen_projection L B xs v hB hL hHKZ hm hv hx
  obtain ⟨hbase, hcut, _⟩ := hinit d hd
  have hfirst : 16 * d ≤ (call xs 0 v n).finish := by
    rw [Frame.finish, Frame.cut, initial_result]
    change 16 * d ≤ 0 + _
    rw [Nat.zero_add]
    exact hcut
  have ht := plan_trace hm (lengths_nonneg xs B hx) hv
  have hinc := ht.increasing
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp (head_plan xs v n)
  rw [hrest] at hinc
  refine ⟨hbase, fun f hf => ?_⟩
  have hf' : 16 * d ≤ f.finish := by
    rw [hrest] at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hfirst
    · exact hfirst.trans (List.pairwise_cons.mp hinc |>.1 f hf).le
  have ha := (ht.context f hf).bounded
  rw [(f.ranks L B hB hL ha).2, Frame.remaining]
  have := f.finish_le ha
  exact ⟨hf', by omega⟩

end

end CVPRelease.Spine
