import ExactCVP.ReleaseTruncate

/-!
# Signed edge widths and padded sides

Each edge family is translated by its own minimum. The translation costs at
most one extra bit. The three witness digits occupy positions below `N^3`.
-/

namespace CVPRelease.TilePrice

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum Truncate

variable {N w h : ℕ} {β : Type*}

/-- A bound on every absolute binary length, including zero of length zero. -/
def EdgeWidth (w : ℕ) (A : Edge N) : Prop := ∀ i j, (A i j).natAbs.size ≤ w

/-- The three cyclic tables may have different minima and different signs. -/
def TaskWidth (w : ℕ) (j : Task N β) : Prop :=
  EdgeWidth w j.ab ∧ EdgeWidth w j.bc ∧ EdgeWidth w j.ca

/-- A polynomial in the input width and the binary length of the side. -/
def heightBound (w s : ℕ) : ℕ := w + 3 * s + 1

private theorem entry_indices {α : Type} {e : Fin N → Fin N → α} {z : α}
    (hz : z ∈ entries e) : ∃ i j, e i j = z := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hz
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
  exact ⟨i, j, hj⟩

/-- The default for the empty family also satisfies the width bound. -/
theorem edgeMin_width {A : Edge N} (hw : EdgeWidth w A) :
    (edgeMin A).natAbs.size ≤ w := by
  unfold edgeMin
  cases he : (entries A).min? with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨i, j, eq⟩ := entry_indices (List.min?_eq_some_iff.mp he).1
    exact eq ▸ hw i j

theorem translated_lt {A : Edge N} (hw : EdgeWidth w A) (i j : Fin N) :
    (A i j - edgeMin A).toNat < 2 ^ (w + 1) := by
  have a := Nat.size_le.mp (hw i j)
  have b := Nat.size_le.mp (edgeMin_width hw)
  rw [pow_succ]
  omega

private theorem digit_lt (i : Fin N) {d : ℕ} (hd : d ≤ 2) : i.val * N^d < N^3 := by
  have pos := Nat.zero_lt_of_lt i.isLt
  calc
    _ < N * N^d := Nat.mul_lt_mul_of_pos_right i.isLt (pow_pos pos d)
    _ ≤ N * N^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos hd)
    _ = N^3 := (pow_succ' N 2).symm

private theorem packed_lt {a b : ℕ} (ha : a < 2 ^ (w + 1)) (hb : b < N^3) :
    N^3 * a + b < 2 ^ heightBound w N.size := by
  calc
    _ < N^3 * (a + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hb _
    _ ≤ N^3 * 2 ^ (w + 1) := Nat.mul_le_mul_left _ ha
    _ ≤ (2^N.size)^3 * 2 ^ (w + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_size_self N).le 3)
    _ = _ := by
      rw [← pow_mul, ← pow_add, heightBound, Nat.mul_comm N.size]
      congr 1
      omega

/-- A separate low-digit estimate for each of AB, BC and CA. -/
theorem encode_fits {A B C : Edge N} (ha : EdgeWidth w A) (hb : EdgeWidth w B)
    (hc : EdgeWidth w C) : Fits (encode A B C) (heightBound w N.size) := by
  intro i j
  refine ⟨packed_lt (translated_lt ha i j) (digit_lt i le_rfl),
    packed_lt (translated_lt hb i j) ?_, packed_lt (translated_lt hc i j) ?_⟩
  · simpa only [pow_one] using digit_lt i (d := 1) (by decide)
  · simpa only [pow_zero, mul_one] using digit_lt i (d := 0) (by decide)

/-- The measured height has a one-bit minimum, even for an all-zero block. -/
theorem height_le_of_fits {x : Block N} (hh : 0 < h) (hx : Fits x h) :
    height x ≤ h := by
  have top : highest x < 2^h := by
    unfold highest
    cases he : (entries x.ab ++ entries x.bc ++ entries x.ca).max? with
    | none => exact Nat.two_pow_pos _
    | some a =>
      have mem := (List.max?_eq_some_iff.mp he).1
      rw [List.mem_append, List.mem_append] at mem
      rcases mem with (m | m) | m
      · obtain ⟨i, j, rfl⟩ := entry_indices m
        exact (hx i j).1
      · obtain ⟨i, j, rfl⟩ := entry_indices m
        exact (hx i j).2.1
      · obtain ⟨i, j, rfl⟩ := entry_indices m
        exact (hx i j).2.2
  unfold height
  by_cases hz : highest x = 0
  · rw [hz]
    exact hh
  · exact (Nat.log2_lt hz).mpr top

theorem height_encode_le {A B C : Edge N} (ha : EdgeWidth w A) (hb : EdgeWidth w B)
    (hc : EdgeWidth w C) : height (encode A B C) ≤ w + 3 * N.size + 1 :=
  height_le_of_fits (Nat.succ_pos _) (encode_fits ha hb hc)

theorem task_height_le {j : Task N β} (hw : TaskWidth w j) :
    height (encode j.ab j.bc j.ca) ≤ heightBound w N.size :=
  height_encode_le hw.1 hw.2.1 hw.2.2

/-- This dilation works also when the height dominates the side. -/
def dilation (w : ℕ) : ℕ := 2 * (w + 4)

theorem padSize_lt (hN : 0 < N) (hh : h ≤ heightBound w N.size) :
    padSize N h < dilation w * N := by
  have size : N.size ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have mul : w ≤ w * N := Nat.le_mul_of_pos_right w hN
  have mx : max 2 (max N h) ≤ (w + 4) * N := by
    rw [Nat.add_mul]
    unfold heightBound at hh
    omega
  rw [dilation, Nat.mul_assoc]
  obtain ⟨_, _, _, _, upper, _⟩ := padSize_spec N h
  exact upper.trans_le (Nat.mul_le_mul_left 2 mx)

theorem task_padSize (hN : 0 < N) {j : Task N β} (hw : TaskWidth w j) :
    let h := height (encode j.ab j.bc j.ca)
    let p := padSize N h
    2 ≤ p ∧ N ≤ p ∧ h ≤ p ∧ p < dilation w * N := by
  intro h p
  obtain ⟨nle, two, hle, _⟩ := padSize_spec N h
  exact ⟨two, nle, hle, padSize_lt hN (task_height_le hw)⟩

#print axioms EdgeWidth
#print axioms TaskWidth
#print axioms heightBound
#print axioms entry_indices
#print axioms edgeMin_width
#print axioms translated_lt
#print axioms digit_lt
#print axioms packed_lt
#print axioms encode_fits
#print axioms height_le_of_fits
#print axioms height_encode_le
#print axioms task_height_le
#print axioms dilation
#print axioms padSize_lt
#print axioms task_padSize

end CVPRelease.TilePrice
