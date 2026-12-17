import ExactCVP.ReleaseCorrFrameReuse

/-!
# Arbitrary gap contents and dirty initial work arrays

The witness uses additional padding in the supplied packed layout.
Only the real move count is installed in register 27. Neither the
preloaded words in the gap nor the prior work values have a size bound.
-/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open CVPBase.Distance.Rows (Layout)
open CVP.ResidentPack (layout cp up)
open Correction (count Ready)

variable {m n base : ℕ} {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ}
    {c : Fin n → ℤ} {us : List (Fin n → ℤ)} {u v : Memory}

/-- Replacing just the gap preserves every field of the resident input. -/
theorem ready_gap {l : Layout} {point moves : ℕ}
    (h : Ready B t c us l base point moves u)
    (edit : SameOutside (Finset.Ico 30 base) u v) : Ready B t c us l base point moves v := by
  have := h.room
  refine ⟨h.input.congr ?_ ?_ ?_, h.room⟩
  · exact fun i _ hi => edit i (by simp only [Finset.mem_Ico]; omega)
  · exact fun j _ => edit _ (by simp only [Finset.mem_Ico]; omega)
  · exact fun i hi => edit i (by simp only [Finset.mem_Ico]; omega)

/-- Install a finite collection of arbitrary signed words in sparse memory. -/
theorem overlay (u : Memory) (E : Finset ℕ) (f : ℕ → ℤ) :
    ∃ v : Memory, (∀ i ∈ E, v i = f i) ∧ SameOutside E u v := by
  let value := fun i => if i ∈ E then f i else u i
  have support (i : ℕ) (nz : value i ≠ 0) : i ∈ E ∪ u.support := by
    by_cases h : i ∈ E
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by simpa [value, h] using nz))
  exact ⟨Finsupp.onFinset _ value support, fun _ hi => ite_eq_left hi,
    fun _ hi => ite_eq_right hi⟩

/-- All of these ranges can be prescribed by a single arbitrary function. -/
structure Dirty (base N point : ℕ) (f : ℕ → ℤ) (u : Memory) : Prop where
  scratch : ∀ i, i < 18 ∨ i = 29 → u i = f i
  prior : ∀ i, 30 ≤ i → i < base → u i = f i
  scores : ∀ i, base ≤ i → i < base+N → u i = f i
  work : ∀ i, base+N+8 ≤ i → i < point → u i = f i

/-- The rank, dimensions, move count, cap and signs are all unrestricted.
The two control words and candidate array are included in `Dirty.work`. -/
theorem resident (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (cap : ℕ) (low : 30 ≤ base) (f : ℕ → ℤ) :
    let N := count us
    let M := N + (base-30) + 1
    let l := layout m n M
    ∃ u : Memory, Ready B t c us l base (cp n M) (up m n M) u ∧
      base+N+9 < l.coeff ∧ u 28 = ↑cap ∧ Dirty base N (cp n M) f u := by
  intro N M l
  let extra : List (Fin n → ℤ) := List.replicate (base-30) 0
  obtain ⟨old, ready, space, reg, _, _⟩ := Correction.padded B t c (us ++ extra) cap 0 0
  have len : count (us ++ extra) = N+(base-30) := by
    simp [count, N, extra]; omega
  rw [len] at ready space
  have matchAddr : base+N = 30+(N+(base-30)) := by omega
  have room : base+N+9 < l.coeff := by rw [matchAddr]; exact space
  have total : N*n ≤ (N+(base-30))*n := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have src := ready.input.source
  have oldHeader := src.header
  have start : l.coeff + (N+(base-30))*n ≤ cp n M := by
    rw [← len]; exact ready.high
  have mat : l.coeff + (N+(base-30))*n ≤ l.matrix := by
    rw [← len]; exact src.matrixLow
  have tgt : l.coeff + (N+(base-30))*n ≤ l.target := by
    rw [← len]; exact src.targetLow
  have mov : l.coeff + (N+(base-30))*n ≤ up m n M := by
    rw [← len]; exact src.movesLow
  let replace := fun i =>
    if i = 26 then (↑base : ℤ) else if i = 27 then ↑N else
    if (18 ≤ i ∧ i ≤ 28) ∨ (base+N ≤ i ∧ i < base+N+8) then old i else f i
  obtain ⟨u, updated, kept⟩ := overlay old (Finset.range (cp n M)) replace
  have before (i : ℕ) (hi : i < cp n M) : u i = replace i := updated i (Finset.mem_range.mpr hi)
  have after (i : ℕ) (hi : cp n M ≤ i) : u i = old i := kept i (by simp [hi])
  have regs (i : ℕ) (lo : 18 ≤ i) (hi : i < 26) : u i = old i := by
    rw [before _ (by omega)]
    simp (disch := omega) only [replace, ite_eq_right, ite_eq_left]
  have table : u 26 = ↑base := by rw [before _ (by omega)]; simp [replace]
  have size : u 27 = ↑N := by rw [before _ (by omega)]; simp [replace]
  have capReg : u 28 = ↑cap := by rw [before _ (by omega)]; simp [replace, reg]
  have descriptor (i : ℕ) (hi : i ≤ 7) : u (base+N+i) = u (18+i) := by
    rw [before _ (by omega), regs _ (by omega) (by omega)]
    simp (disch := omega) only [replace, ite_eq_right, ite_eq_left]
    rw [matchAddr, ← len]
    exact ready.input.descriptor i hi
  have head : CVPBase.Selection.Batch.Header u l m n base N := by
    refine ⟨low, ?_, ?_, ?_, ?_, ?_, ?_, table, size⟩
    all_goals rw [regs _ (by decide) (by decide)]
    all_goals first | exact oldHeader.rows | exact oldHeader.cols | exact oldHeader.matrix
                    | exact oldHeader.target | exact oldHeader.coeff | exact oldHeader.stride
  refine ⟨u, ⟨⟨⟨head, (regs 24 (by decide) (by decide)).trans src.pointAddr,
      (regs 25 (by decide) (by decide)).trans src.movesAddr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, descriptor, .of_high le_rfl (Nat.le_add_right ..)
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))⟩, room.le⟩, room, capReg, ?_⟩
  · change base + N ≤ _; omega
  · change l.coeff + N*n ≤ l.matrix; omega
  · change l.coeff + N*n ≤ l.target; omega
  · change l.coeff + N*n ≤ cp n M; omega
  · change l.coeff + N*n ≤ up m n M; omega
  · intro i j
    exact (after (l.matrix + i.val*l.stride + j.val) (by
      have : cp n M + n = l.matrix := rfl
      omega)).trans (src.matrix i j)
  · intro i
    exact (after (l.target + i.val) (by
      have : cp n M + n + m*n = l.target := rfl
      omega)).trans (src.target i)
  · intro j
    exact (after _ (by omega)).trans (src.current j)
  · intro i x get j
    have found : (0::(us ++ extra))[i]? = some x := by
      change ((0::us) ++ extra)[i]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose, get]
    exact (after (up m n M + i*n+j.val) (by
      have : cp n M + n + m*n + m = up m n M := rfl
      omega)).trans (src.moves i x found j)
  · change base+N+8 ≤ _; omega
  · constructor
    all_goals
      intro i
      intros
      rw [before _ (by omega)]
      simp (disch := omega) only [replace, ite_eq_right]

end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.ready_gap
#print axioms CVPRelease.CorrFrame.resident
