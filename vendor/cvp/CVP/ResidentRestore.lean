module

public import CVP.ResidentMoves

/-!
# Restoring the correction parameters after a batch

The batch preserves the score address and count in 26 and 27. Their sum
points at eight saved words (registers 18 through 25) immediately after
the scores. Loading them leaves the returned key and index untouched.
-/

@[expose] public section
namespace CVP.ResidentRestore

open LinftySVP.Algorithm CVPBase.RAM CVPBase.Distance CVPBase.Selection

/-- A constant-size block for the eight header words. -/
def loads (d : ℕ) : ℕ → Program
  | 0 => [.load d 4]
  | k+1 => [.load d 4, .add 4 4 5] ++ loads (d+1) k

def code : Program := [.add 4 26 27, .const 5 1] ++ loads 18 7

@[simp] theorem code_length : code.length = 17 := rfl

variable {P : Program} {e d k ptr w base N : ℕ} {m : Memory}

private theorem read_word (op : P[e]? = some (.load d 4)) (hd : d < 26)
    (addr : m 4 = ↑ptr) (hw : ptr.size ≤ w) (hv : bits (m ptr) ≤ w) :
    Path P 26 (Row.rate w) e m (e+1) (m.update d (m ptr)) 1 := by
  refine .one op (by simp [permitted, hd]) ?_ ?_
  · simp [FasterSVP.RAM.Instr.exec, addr]
  · change 1 + d.size + 3 + bits (m 4) + bits (m (m 4).toNat) ≤ Row.rate w
    rw [addr, Int.toNat_natCast]
    change 1 + d.size + 3 + ptr.size + bits (m ptr) ≤ Row.rate w
    have : d.size ≤ 5 := Nat.size_le.mpr (by omega)
    unfold Row.rate
    omega

private theorem load_path (place : Structured.At P e (loads d k))
    (hd : 18 ≤ d) (endReg : d+k < 26) (high : 30 ≤ ptr)
    (addr : m 4 = ↑ptr) (one : m 5 = 1) (hw : (ptr+k).size ≤ w)
    (hv : ∀ i ≤ k, bits (m (ptr+i)) ≤ w) :
    ∃ r, Path P 26 (Row.rate w) e m (e+(2*k+1)) r (2*k+1) ∧
      (∀ i ≤ k, r (d+i) = m (ptr+i)) ∧
      (∀ i, i ≠ 4 → (i < d ∨ d+k < i) → r i = m i) := by
  induction k generalizing e d ptr m with
  | zero =>
    have op : P[e]? = some (.load d 4) := place 0 (by simp [loads])
    refine ⟨_, read_word op endReg addr hw (hv 0 le_rfl), ?_, ?_⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      simp
    · intro i _ hi
      rw [Finsupp.update_apply, ite_eq_right (by omega)]
  | succ k ih =>
    rw [loads] at place
    let a := m.update d (m ptr)
    let b := a.update 4 (↑ptr+1)
    have pw := (Nat.size_le_size (Nat.le_add_right ..)).trans hw
    have unit : 1 ≤ w := (Nat.size_le_size (by omega : 1 ≤ ptr+k.succ)).trans hw
    have first : Path P 26 (Row.rate w) e m (e+1) a 1 :=
      read_word (place.left 0 (by simp)) (by omega) addr pw (hv 0 (by omega))
    have a4 : a 4 = ↑ptr := by
      dsimp only [a]
      rw [Finsupp.update_apply, ite_eq_right (by omega), addr]
    have a5 : a 5 = 1 := by
      dsimp only [a]
      rw [Finsupp.update_apply, ite_eq_right (by omega), one]
    have second : Path P 26 (Row.rate w) (e+1) a (e+2) b 1 :=
      Batch.add_reg (place.left 1 (by simp) : P[e+1]? = some (.add 4 4 5))
        (by decide) (by decide) (by decide) (by decide) a4 a5 pw unit
    have p := first.seq second
    have b4 : b 4 = ↑(ptr+1) := by simp [b]
    have b5 : b 5 = 1 := by simp [b, Finsupp.update_apply, a5]
    have hv' (i : ℕ) (hi : i ≤ k) : bits (b (ptr+1+i)) ≤ w := by
      rw [p.frame (by omega), show ptr+1+i = ptr+(i+1) by omega]
      exact hv (i+1) (by omega)
    have hw' : (ptr+1+k).size ≤ w := by rwa [show ptr+1+k = ptr+k.succ by omega]
    obtain ⟨r, rest, data, keep⟩ :=
      ih (e := e+2) place.right (by omega) (by omega) (by omega) b4 b5 hw' hv'
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [show 2 * k.succ + 1 = 2 + (2*k+1) by omega, ← Nat.add_assoc]
      exact p.seq rest
    · rintro (_ | i) hi
      · simp only [Nat.add_zero]
        rw [keep d (by omega) (by omega)]
        dsimp only [b, a]
        rw [Finsupp.update_apply, ite_eq_right (by omega)]
        simp
      · rw [show d + i.succ = d+1+i by omega, data i (by omega), p.frame (by omega)]
        rw [show ptr + i.succ = ptr+1+i by omega]
    · intro i hi hi'
      rw [keep _ hi (by omega)]
      dsimp only [b, a]
      rw [Finsupp.update_apply, ite_eq_right hi, Finsupp.update_apply, ite_eq_right (by omega)]

theorem restore (place : Structured.At P e code)
    (addr : m 26 = ↑base) (count : m 27 = ↑N) (low : 30 ≤ base)
    (hw : (base + N + 7).size ≤ w) (hv : ∀ j ≤ 7, bits (m (base+N+j)) ≤ w) :
    ∃ r, Path P 26 (Row.rate w) e m (e+17) r 17 ∧
      (∀ j ≤ 7, r (18+j) = m (base+N+j)) ∧ r 2 = m 2 ∧ r 3 = m 3 := by
  unfold code at place
  let a := m.update 4 ((base:ℤ) + N)
  let b := a.update 5 1
  have first : Path P 26 (Row.rate w) e m (e+1) a 1 :=
    Batch.add_reg (place.left 0 (by decide) : P[e]? = some (.add 4 26 27))
      (by decide) (by decide) (by decide) (by decide) addr count
      ((Nat.size_le_size (by omega : base ≤ base + N + 7)).trans hw)
      ((Nat.size_le_size (by omega : N ≤ base + N + 7)).trans hw)
  have second : Path P 26 (Row.rate w) (e+1) a (e+2) b 1 := by
    refine .one (i := .const 5 1) (place.left 1 (by decide)) rfl rfl ?_
    change 5 ≤ Row.rate w
    unfold Row.rate
    omega
  have p := first.seq second
  have b4 : b 4 = ↑(base + N) := by simp [b, a, Finsupp.update_apply]
  have b5 : b 5 = 1 := by simp [b]
  obtain ⟨r, rest, data, keep⟩ := load_path (d := 18) (k := 7) (e := e+2)
    place.right (by decide) (by decide) (by omega) b4 b5 hw
    (by intro j hj; rw [p.frame (by omega)]; exact hv j hj)
  refine ⟨r, p.seq rest, ?_, ?_, ?_⟩
  · intro j hj
    rw [data j hj, p.frame (by omega)]
  · rw [keep _ (by decide) (by decide)]
    simp [b, a, Finsupp.update_apply]
  · rw [keep _ (by decide) (by decide)]
    simp [b, a, Finsupp.update_apply]

end CVP.ResidentRestore
