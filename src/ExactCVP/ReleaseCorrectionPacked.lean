import ExactCVP.ReleaseCorrectionUniform

/-!
# A witness for the reusable calling convention

The construction describes a resident image, with no claim that preparing
the rational operands is part of the correction run. It leaves both the
counter and spill arbitrary. The extra row is padding and is never scanned.
-/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Memory State)
open CVP.ResidentPack (layout cp up memory entry)
open CVPBase.Distance.Rows (Layout)

variable {m n N : ℕ}

/-- A finite replacement below the candidate array. -/
private theorem replace_low (mem : Memory) (endAddr : ℕ) (f : ℕ → ℤ) :
    ∃ u : Memory, (∀ i, i < endAddr → u i = f i) ∧
      ∀ i, endAddr ≤ i → u i = mem i := by
  let g := fun i => if i < endAddr then f i else mem i
  have support : ∀ i, g i ≠ 0 → i ∈ Finset.range endAddr ∪ mem.support := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_range, Finsupp.mem_support_iff]
    by_cases h : i < endAddr
    · exact Or.inl h
    · exact Or.inr (by simpa [g, h] using hi)
  refine ⟨Finsupp.onFinset _ g support, ?_, ?_⟩
  · exact fun i hi => ite_eq_left hi
  · exact fun i hi => ite_eq_right (not_lt.mpr hi)

theorem padded_extent (m n N : ℕ) :
    extent m n N (layout m n (N+1)) (cp n (N+1)) (up m n (N+1)) ≤
      40 + N + (2*N+3)*n + m*n + m := by
  unfold extent up layout cp
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

theorem padded_address (e m n N : ℕ) :
    addressLength e m n N (layout m n (N+1)) (cp n (N+1)) (up m n (N+1)) ≤
      (max (e+132) (40 + N + (2*N+3)*n + m*n + m)).size := by
  apply Nat.size_le_size
  have h := padded_extent m n N
  refine max_le (max_le_max le_rfl h) ?_
  unfold layout cp
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- The hypothesis of the caller is realizable for every rectangular
instance, signed initial counter and arbitrary initial spill value. -/
theorem padded (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (cap : ℕ) (dirty spill : ℤ) :
    let N := count us
    let l := layout m n (N+1)
    ∃ u : Memory, Ready B t c us l 30 (cp n (N+1)) (up m n (N+1)) u ∧
      30+N+9 < l.coeff ∧ u 28 = ↑cap ∧ u (30+N+8) = dirty ∧ u (30+N+9) = spill := by
  intro N l
  let old := memory B t c (us ++ [0]) 0
  have len : (0::(us ++ [0])).length = N+1 := by simp [N, count]
  have orig := entry B t c (us ++ [0]) 0
  dsimp only at orig
  rw [len] at orig
  have x := orig.source
  have H := x.header
  have coeff : l.coeff = 30+N+10 := by simp only [l, layout]; omega
  let f := fun i => if i < 27 then old i else if i = 27 then (↑N : ℤ)
    else if i = 28 then ↑cap else if i = 30+N+8 then dirty else if i = 30+N+9 then spill
    else old (18+(i-(30+N)))
  obtain ⟨u, low, high⟩ := replace_low old l.coeff f
  have reg (j : ℕ) (hj : j < 27) : u j = old j := (low j (by omega)).trans (ite_eq_left hj)
  have h27 : u 27 = ↑N := by rw [low _ (by omega)]; simp [f]
  have h28 : u 28 = ↑cap := by rw [low _ (by omega)]; simp [f]
  have back (i : ℕ) (hi : i ≤ 7) : u (30+N+i) = u (18+i) := by
    rw [low _ (by omega), reg _ (by omega)]
    simp (disch := omega) only [f, ite_eq_right, Nat.add_sub_cancel_left]
  have size : N*n ≤ (N+1)*n := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have mat : l.coeff+(N+1)*n ≤ l.matrix := le_of_eq_of_le rfl (Nat.le_add_right ..)
  have tg : l.matrix ≤ l.target := Nat.le_add_right ..
  have mv : l.target ≤ up m n (N+1) := Nat.le_add_right ..
  have col : l.coeff+(N+1)*n = cp n (N+1) := rfl
  refine ⟨u, ⟨⟨⟨⟨le_rfl, (reg 18 (by decide)).trans H.rows, (reg 19 (by decide)).trans H.cols,
    (reg 20 (by decide)).trans H.matrix, (reg 21 (by decide)).trans H.target,
    (reg 22 (by decide)).trans H.coeff, (reg 23 (by decide)).trans H.stride,
    (reg 26 (by decide)).trans H.table, h27⟩, (reg 24 (by decide)).trans x.pointAddr,
    (reg 25 (by decide)).trans x.movesAddr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, back, .of_high le_rfl tg (tg.trans mv)⟩, ?_⟩, by omega, h28, ?_, ?_⟩
  · change 30+N ≤ _; omega
  · change l.coeff+N*n ≤ l.matrix; omega
  · change l.coeff+N*n ≤ l.target; omega
  · change l.coeff+N*n ≤ cp n (N+1); omega
  · change l.coeff+N*n ≤ up m n (N+1); omega
  · intro i j
    exact (high _ (by omega)).trans (x.matrix i j)
  · intro i
    exact (high _ (by omega)).trans (x.target i)
  · intro j
    exact (high _ (by omega)).trans (x.current j)
  · intro i y get j
    have found : (0::(us ++ [0]))[i]? = some y := by
      change ((0::us) ++ [0])[i]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose, get]
    exact (high _ (by omega)).trans (x.moves i y found j)
  · change 30+N+8 ≤ _; omega
  · change 30+N+9 ≤ _; omega
  · rw [low _ (by omega)]
    simp (disch := omega) only [f, ite_eq_right, ↓reduceIte]
  · rw [low _ (by omega)]
    simp (disch := omega) only [f, ite_eq_right, ↓reduceIte]

end CVPRelease.Correction
#print axioms CVPRelease.Correction.padded
