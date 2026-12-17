import ExactCVP.ReleaseMovesSample

/-!
# Prefixes of one common stream

The cold client can take its prefix before applying the squared test. It
can also use the same prefix of the preprocessed hot list. Both views are
pointwise equal, and the correction pass count charges only the short table.
-/

namespace CVPRelease.Moves

open CVP CVP.FixedMoves CVP.ListCard CVP.GaussianMass
open GDD.Prob

variable {m n u a b R T : ℕ} (A : Spec.Basis m n)

/-- Limit the input first, so no test is run on the remaining suffix. -/
def takeMoves (u R : ℕ) (xs : List (Spec.Coeff n)) : List (Spec.Coeff n) :=
  keep A u (xs.take R)

theorem takeMoves_eq (u R : ℕ) (xs : List (Spec.Coeff n)) :
    takeMoves A u R xs = (keep A u xs).take R := List.map_take

theorem takeMoves_length (u R : ℕ) (xs : List (Spec.Coeff n)) :
    (takeMoves A u R xs).length = min R xs.length := by
  rw [takeMoves, keep_length, List.length_take]

theorem takeMoves_bound (u R : ℕ) (xs : List (Spec.Coeff n)) :
    ∀ c ∈ takeMoves A u R xs, ‖point A c‖ ≤ (2:ℝ)^u := keep_bound A u _

theorem takeMoves_append (u : ℕ) {xs : List (Spec.Coeff n)} (h : R ≤ xs.length)
    (ys : List (Spec.Coeff n)) :
    takeMoves A u R (xs ++ ys) = takeMoves A u R xs := by
  rw [takeMoves, List.take_append_of_le_length h]
  rfl

theorem take_takeMoves (u : ℕ) (h : R ≤ T) (xs : List (Spec.Coeff n)) :
    (takeMoves A u T xs).take R = takeMoves A u R xs := by
  rw [takeMoves_eq, takeMoves_eq, List.take_take, min_eq_left h]

/-- The actual score list has exactly one extra row for zero. Its contents
and length are unchanged by any suffix beyond the prefix budget. -/
theorem prefix_keys (u : ℕ) (t : Fin m → ℚ) (c : Spec.Coeff n)
    {xs : List (Spec.Coeff n)} (h : R ≤ xs.length) (ys : List (Spec.Coeff n)) :
    keys A t c (takeMoves A u R (xs ++ ys)) = keys A t c (takeMoves A u R xs) ∧
      (keys A t c (takeMoves A u R xs)).length = R+1 := by
  rw [takeMoves_append A u h ys]
  simp only [keys, rows, List.length_map, List.length_cons, takeMoves_length,
    min_eq_left h, and_self]

/-- Count the keys visited in all passes of capped correction, including
the final stationarity test or an exhausted last pass. The bound depends
only on the requested prefix, even when the supplied list is much longer. -/
theorem prefix_scan_bound (R cap : ℕ) (t : Fin m → ℚ) (c : Spec.Coeff n)
    (xs : List (Spec.Coeff n)) :
    let moves := xs.take R
    (correct A t moves cap c).2 * (keys A t c moves).length ≤ cap * (R+1) := by
  intro moves
  have passes : (correct A t moves cap c).2 ≤ cap := by
    obtain ⟨j, _, _, last⟩ := correct_spec A t moves c cap
    rcases last with ⟨_, he⟩ | ⟨lt, _, he⟩
    · rw [he]
    · rw [he]
      exact Nat.succ_le_of_lt lt
  apply Nat.mul_le_mul passes
  simp only [keys, rows, List.length_map, List.length_cons, moves, List.length_take]
  exact Nat.succ_le_succ (min_le_left _ _)

/-- The same bound applies when preprocessing only the requested raw prefix. -/
theorem correction_scan_bound (u R cap : ℕ) (t : Fin m → ℚ) (c : Spec.Coeff n)
    (xs : List (Spec.Coeff n)) :
    let moves := takeMoves A u R xs
    (correct A t moves cap c).2 * (keys A t c moves).length ≤ cap * (R+1) := by
  rw [takeMoves_eq]
  exact prefix_scan_bound A R cap t c (keep A u xs)

variable {S : FasterSVP.RAM.Program} {ρ : ℝ} (hS : Spec.ExactSVP S ρ)

/-- Exact marginal, including the empty and full prefixes. -/
theorem stream_take (u : ℕ) (h : R ≤ T) :
    (stream A hS u T).map (List.take R) = stream A hS u R := by
  rw [stream, stream, ← Routed.same_iid, ← Routed.same_iid]
  exact Poisson.iid_take _ h

theorem takeMoves_law {d k : ℕ} (h : repetitions (Weak.height A u) d k ≤ T) :
    (stream A hS u T).map (takeMoves A u (repetitions (Weak.height A u) d k)) =
      sample A hS u d k := by
  rw [sample, height_eq, ← stream_take A hS u h, PMF.map_comp]
  rfl

theorem map_keep_take (u R : ℕ) (μ : PMF (List (Spec.Coeff n))) :
    (μ.map (keep A u)).map (List.take R) = μ.map (takeMoves A u R) := by
  rw [PMF.map_comp]
  exact congrArg (fun f => μ.map f) (funext fun xs => (takeMoves_eq A u R xs).symm)

/-- A short prefix of the clipped hot list has exactly the cold law. -/
theorem sample_take (u k : ℕ) (hab : a ≤ b) :
    (sample A hS u b k).map (List.take (repetitions (Weak.height A u) a k)) =
      sample A hS u a k := by
  rw [sample, height_eq, map_keep_take]
  exact takeMoves_law A hS (repetitions_mono (Weak.height A u) k hab)

/-- Every supported long list gives the exact short length and radius,
irrespective of whether either coverage event succeeds. -/
theorem prefix_support {k : ℕ} (hab : a ≤ b) {xs : List (Spec.Coeff n)}
    (hx : xs ∈ (sample A hS u b k).support) :
    let ys := xs.take (repetitions (Weak.height A u) a k)
    ys.length = repetitions (Weak.height A u) a k ∧
      ∀ c ∈ ys, ‖point A c‖ ≤ (2:ℝ)^u := by
  apply sample_support A hS
  rw [← sample_take A hS u k hab, PMF.mem_support_map_iff]
  exact ⟨xs, hx, rfl⟩

variable (hA : LinearIndependent ℚ A.col)
include hA in
/-- One draw of the long list, with a shorter prefix for the smaller rank
budget. Both guarantees hold simultaneously at the original confidence. -/
theorem shared_prefixes {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (ha : 1 ≤ a) (hab : a ≤ b) (hn : 132*b ≤ n)
    (gx : logRatio (groupOf A) (Real.sqrt (x:ℝ)) ≤ 17*a)
    (gy : logRatio (groupOf A) (Real.sqrt (y:ℝ)) ≤ 17*b)
    (rx : 4*n*Real.sqrt (x:ℝ) ≤ (2:ℝ)^u)
    (ry : 4*n*Real.sqrt (y:ℝ) ≤ (2:ℝ)^u) (k : ℕ) :
    1 - 1 / (2:ℝ)^k ≤ eventProb (sample A hS u b k)
      {xs | NetDepth.Covered A a x (xs.take (repetitions (Weak.height A u) a k)) ∧
        NetDepth.Covered A b y xs} := by
  let short := List.take (α := Spec.Coeff n) (repetitions (Weak.height A u) a k)
  let E := short ⁻¹' {xs | NetDepth.Covered A a x xs}
  let F := {xs | NetDepth.Covered A b y xs}
  let μ := sample A hS u b k
  have first : eventProb μ Eᶜ ≤ 1 / (2:ℝ)^(k+2) := by
    have h := sample_failure A hS hA hx ha (by omega) gx rx k
    rw [← sample_take A hS u k hab, eventProb_map] at h
    exact h
  have second : eventProb μ Fᶜ ≤ 1 / (2:ℝ)^(k+2) :=
    sample_failure A hS hA hy (ha.trans hab) hn gy ry k
  have both := (eventProb_union_le μ Eᶜ Fᶜ).trans (add_le_add first second)
  rw [← Set.compl_inter, eventProb_compl, pow_add] at both
  change 1 - 1 / (2:ℝ)^k ≤ eventProb μ (E ∩ F)
  apply sub_le_comm.mp
  refine both.trans ?_
  have pos : 0 < (2:ℝ)^k := by positivity
  field_simp
  norm_num

end CVPRelease.Moves
