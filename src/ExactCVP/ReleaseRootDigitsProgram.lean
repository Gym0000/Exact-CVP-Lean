import ExactCVP.ReleaseRootDigitsChain

/-!
# From an arbitrary child to the complete raw-list program

The conditional estimate uses the actual child width. The unconditional
one uses the number of requests on a path or, more coarsely, the residual
rank. Neither budget depends on the confidence or on the repetition count.
-/

namespace CVPRelease.RootDigits

open CVP.Parameters
open Spec (Basis Coeff)
open RecursiveWidth (Path Tape)
open CVPBase.Encoding (encode)

variable {m l n b a d r R W V Y U : ℕ} {t : Fin m → ℚ} {Q : ℚ}

theorem Rows.payload {ys : List (Coeff l)} (h : Rows U ys) :
    (encode (ys.flatMap List.ofFn)).length ≤ ys.length * (l * (2*U+2)) :=
  RecursiveWidth.payload_length h.strict

section Split

variable {A : Basis m (15*d+r)} {xs : Child A Q n} {zs : List (Coeff (15*d+r))}

/-- A single polynomial chosen even before running the window search. -/
theorem uniform (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs)
    (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support) :
    Rows (Y + budget m (15*d+r) n W V) zs :=
  (forest full ha ht pos hv hn hy hz).2.mono (Nat.add_le_add_left
    (increment_mono le_rfl le_rfl le_rfl le_rfl le_rfl (depth_le A Q hn)) _)

/-- A fully evaluated input budget is bounded by the same polynomial
with independent field and magnitude allowances. -/
theorem width_le (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs) :
    width A t Q n xs ≤ Y + budget m (15*d+r) n W V :=
  Nat.add_le_add (rows_iff.mp hy) (increment_mono le_rfl le_rfl le_rfl
    (LevelBits.inputWidth_le_iff.mpr ⟨ha, ht⟩) (CenterBits.fits_iff.mp hv) (depth_le A Q hn))

/-- Combine any actual recursive path, even with nonstandard fuel and
confidence, with any top tape supported conditionally on its return. -/
theorem path_roots {f : ℕ} {ts : List Tape} (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n)
    (path : Path n b f A t Q xs ts)
    (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support) :
    let l := 15*d+r
    let c := ts.length * stepBits m l n W V
    let B := c + increment m l n W V (Forest.depth A Q n+1)
    ts.length ≤ l-(Projector.step A Q n).cut.val ∧
      Rows c xs ∧ Rows B zs ∧ B ≤ total m l n W V := by
  intro l c B
  obtain ⟨count, table⟩ := all_paths full ha ht pos hv hn path
  have child : Rows c xs := fun y hy => (table.fits y hy).size
  refine ⟨count, child, (forest full ha ht pos hv hn child hz).2, ?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (count.trans (Nat.sub_le ..)))
    (increment_mono le_rfl le_rfl le_rfl le_rfl le_rfl (depth_le A Q hn))

/-- Keep the exact confidence increase and the post-cut dimension in
a supported execution of the combined program. -/
theorem program (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n)
    (hz : zs ∈ (Forest.program A t Q RecPlan.fair n a R b).support) :
    let l := 15*d+r
    let k := (Projector.step A Q n).cut.val
    let c := (l-k) * stepBits m l n W V
    let B := c + increment m l n W V (Forest.depth A Q n+1)
    zs.length ≤ R * 2^(a+19*d+4*padding n) ∧
      (∃ child, child ∈ (RecPlan.build RecPlan.fair n (b+Regime.logarithm n) A t Q).support ∧
        Rows c child ∧ zs ∈ (Forest.forest A t Q RecPlan.fair n a R child).support) ∧
      Rows B zs ∧ B ≤ total m l n W V := by
  intro l k c B
  obtain ⟨child, hc, mem⟩ := (PMF.mem_support_bind_iff ..).mp hz
  have table := build full ha ht pos hv hn hc
  have hy : Rows c child := fun y h => (table.fits y h).size
  obtain ⟨len, rows⟩ := forest full ha ht pos hv hn hy mem
  exact ⟨len, ⟨child, hc, hy, mem⟩, rows, Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.sub_le ..))
    (increment_mono le_rfl le_rfl le_rfl le_rfl le_rfl (depth_le A Q hn))⟩

theorem program_width (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n)
    (hz : zs ∈ (Forest.program A t Q RecPlan.fair n a R b).support) :
    Rows (total m (15*d+r) n W V) zs := by
  obtain ⟨_, _, rows, le⟩ := program full ha ht pos hv hn hz
  exact rows.mono le

end Split

/-- Runtime split, including its empty output on a malformed split.
The original parameter here is the actual number of columns. -/
theorem general {A : Basis m n} {zs : List (Coeff n)} (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q)
    (hz : zs ∈ (GeneralForest.run RecPlan.fair d A t Q a R b).support) :
    Rows (total m n n W V) zs := by
  have cast {s k : ℕ} (e : 15*d+k = s) (B : Basis m s) (ys : List (Coeff s))
      (ind : LinearIndependent ℚ B.col) (mat : ∀ u j, Spine.Fits W (B u j)) (hs : 0 < s)
      (hy : ys ∈ (GeneralForest.castCall RecPlan.fair m d k s e B t Q a R b).support) :
      Rows (total m s s W V) ys := by
    subst s
    exact program_width ind mat ht pos hv hs hy
  by_cases hn : 0 < n
  · unfold GeneralForest.run at hz
    split at hz
    · exact cast _ _ _ full ha hn hz
    · obtain rfl : zs = [] := (PMF.mem_support_pure_iff ..).mp hz
      exact fun _ h => (List.not_mem_nil h).elim
  · intro _ _ j
    exact (hn (Nat.zero_le j.val |>.trans_lt j.isLt)).elim

/-- Driver-facing raw rows at any positive scale, even outside a retained
grid, with no condition on a schedule or label. -/
theorem raw {A : Basis m n} {zs : List (Coeff n)} (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q)
    (hz : zs ∈ (ForestInput.raw A t Q RecPlan.fair d a b).support) :
    zs.length ≤ ForestInput.count n b * 2^(a+19*d+4*padding n) ∧
      Rows (total m n n W V) zs :=
  ⟨GeneralForest.length A t Q hz, general full ha ht pos hv hz⟩

#print axioms Rows.payload
#print axioms uniform
#print axioms width_le
#print axioms path_roots
#print axioms program
#print axioms program_width
#print axioms general
#print axioms raw

end CVPRelease.RootDigits
