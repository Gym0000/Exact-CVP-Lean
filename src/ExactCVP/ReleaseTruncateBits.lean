import ExactCVP.ReleaseTruncateDense

/-!
# A flat uniform bit tape for the matrix and the common offset

The first `k * n` bits are the entries of the binary matrix in row-major
order. The last `k` bits are the offset. Both zero dimensions are allowed.
-/

namespace CVPRelease.Truncate

open CVP.BinaryFiber CVP.Recombination
open scoped ENNReal

variable {k n : ℕ}

/-- Convert one Boolean to the corresponding element of the binary field. -/
def fieldBit : Bool → Bit
  | false => (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2)
  | true => (⟨1, Nat.lt_succ_self 1⟩ : Fin 2)

def asBool (b : Bit) : Bool := (show Fin 2 from b).val == 1

@[simp] theorem asBool_fieldBit (b : Bool) : asBool (fieldBit b) = b := by
  cases b <;> rfl

@[simp] theorem fieldBit_asBool (b : Bit) : fieldBit (asBool b) = b := by
  revert b
  decide

/-- Slot of a matrix entry in the initial segment of the tape. -/
def rowSlot (i : Fin k) (j : Fin n) : Fin (k * n) :=
  ⟨j.val + n * i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt _) (by
    rw [Nat.add_comm, Nat.mul_comm n i.val, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt)⟩

/-- Executable decoder. In particular no enumeration of matrices is used. -/
def readDraw (bits : Fin (k * n + k) → Bool) : Draw k n :=
  (Matrix.of.toFun fun i j => fieldBit (bits (Fin.castAdd k (rowSlot i j))),
    fun i => fieldBit (bits (Fin.natAdd (k * n) i)))

/-- Entry coordinates and offset coordinates partition the tape. -/
noncomputable def slotEquiv (k n : ℕ) : ((Fin k × Fin n) ⊕ Fin k) ≃ Fin (k * n + k) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- Read one bit of a draw by its structured coordinate. -/
def drawBit (φ : Draw k n) : (Fin k × Fin n) ⊕ Fin k → Bool
  | .inl (i, j) => asBool (φ.1 i j)
  | .inr i => asBool (φ.2 i)

/-- Flat encoder with zero extension beyond the end of the tape. -/
def writeDraw (φ : Draw k n) (i : ℕ) : Bool :=
  if i < k * n then
    if h : i / n < k ∧ i % n < n then
      asBool (φ.1 ⟨i / n, h.1⟩ ⟨i % n, h.2⟩)
    else false
  else if h : i - k * n < k then asBool (φ.2 ⟨i - k * n, h⟩) else false

theorem writeDraw_end (φ : Draw k n) (i : ℕ) (hi : k * n + k ≤ i) :
    writeDraw φ i = false := by
  rw [writeDraw, ite_eq_right (by omega), dite_eq_right (by omega)]

theorem writeDraw_bit (φ : Draw k n) (s : (Fin k × Fin n) ⊕ Fin k) :
    writeDraw φ (slotEquiv k n s).val = drawBit φ s := by
  rcases s with ⟨i, j⟩ | i
  · have hn := Nat.zero_lt_of_lt j.isLt
    change writeDraw φ (j.val + n * i.val) = asBool (φ.1 i j)
    rw [writeDraw, ite_eq_left (show j.val + n * i.val < k * n from (rowSlot i j).isLt)]
    have row : (j.val + n * i.val) / n = i.val := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, zero_add]
    have col : (j.val + n * i.val) % n = j.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    simp only [row, col, i.isLt, j.isLt, and_self, ↓reduceDIte]
  · change writeDraw φ (k * n + i.val) = asBool (φ.2 i)
    rw [writeDraw, ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _))]
    simp only [Nat.add_sub_cancel_left, i.isLt, ↓reduceDIte]

theorem readDraw_bit (bits : Fin (k * n + k) → Bool) (s : (Fin k × Fin n) ⊕ Fin k) :
    drawBit (readDraw bits) s = bits (slotEquiv k n s) := by
  rcases s with ⟨i, j⟩ | i
  · exact asBool_fieldBit _
  · exact asBool_fieldBit _

/-- Equivalence certifying the two executable conversions on the finite tape. -/
noncomputable def drawEquiv (k n : ℕ) : (Fin (k * n + k) → Bool) ≃ Draw k n where
  toFun := readDraw
  invFun φ i := writeDraw φ i.val
  left_inv bits := by
    funext i
    obtain ⟨s, rfl⟩ := (slotEquiv k n).surjective i
    exact (writeDraw_bit (readDraw bits) s).trans (readDraw_bit bits s)
  right_inv φ := by
    apply Prod.ext
    · apply Matrix.ext
      intro i j
      change fieldBit (writeDraw φ (slotEquiv k n (.inl (i, j))).val) = _
      rw [writeDraw_bit, drawBit, fieldBit_asBool]
    · funext i
      change fieldBit (writeDraw φ (slotEquiv k n (.inr i)).val) = _
      rw [writeDraw_bit, drawBit, fieldBit_asBool]

theorem draw_card (k n : ℕ) : Fintype.card (Draw k n) = 2 ^ (k * n + k) := by
  rw [← Fintype.card_congr (drawEquiv k n), Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

theorem uniform_map_equiv {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (e : X ≃ Y) : (uniform X).map e = uniform Y := by
  classical
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · rw [Equiv.apply_symm_apply, ite_eq_left rfl, uniform_apply, uniform_apply, Fintype.card_congr e]
  · intro x hx
    exact ite_eq_right (fun h => hx (e.injective (h.symm.trans (e.apply_symm_apply _).symm)))

/-- Decoding a uniform tape gives exactly the uniform matrix and offset law. -/
theorem readDraw_uniform (k n : ℕ) :
    (uniform (Fin (k * n + k) → Bool)).map readDraw = uniform (Draw k n) :=
  uniform_map_equiv (drawEquiv k n)

/-- A uniform tape followed by the guarded attempt has exactly the cut law. -/
theorem cut_from_bits {α : Type*} (B : ℕ) (cost : Draw k n → ℕ) (attempt : Draw k n → PMF α) :
    (uniform (Fin (k * n + k) → Bool)).bind
        (fun bits => branch B cost attempt (readDraw bits)) = cut B cost attempt := by
  rw [cut, ← readDraw_uniform, PMF.bind_map]
  rfl

#print axioms fieldBit
#print axioms asBool
#print axioms asBool_fieldBit
#print axioms fieldBit_asBool
#print axioms rowSlot
#print axioms readDraw
#print axioms drawBit
#print axioms writeDraw
#print axioms writeDraw_end
#print axioms writeDraw_bit
#print axioms slotEquiv
#print axioms readDraw_bit
#print axioms drawEquiv
#print axioms draw_card
#print axioms uniform_map_equiv
#print axioms readDraw_uniform
#print axioms cut_from_bits

end CVPRelease.Truncate
