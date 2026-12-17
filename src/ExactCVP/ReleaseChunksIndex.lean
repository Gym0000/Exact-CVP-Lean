import ExactCVP.Base
import CVP.BlockIndex

/-! Index arithmetic for streaming a single block and transporting scores. -/

namespace CVPRelease.Chunks

open CVP.BlockSearch

variable {N M K T : ℕ}

/-- This form of ceiling division keeps all machine intermediates at most `max N T`. -/
theorem blocks_eq_succ (hN : 0 < N) (hT : 0 < T) :
    blocks N T = (N - 1) / T + 1 := by
  unfold blocks
  rw [show N + T - 1 = N - 1 + T by omega, Nat.add_div_right _ hT]

theorem block_count_bounds (hN : 0 < N) (hT : 0 < T) :
    0 < blocks N T ∧ blocks N T ≤ N := by
  rw [blocks_eq_succ hN hT]
  refine ⟨Nat.succ_pos _, ?_⟩
  have := Nat.div_le_self (N - 1) T
  omega

/-- Even the last, possibly short, block starts at a real source element. -/
theorem start_lt (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T)) :
    b.val * T < N := by
  have hb := lt_of_lt_of_eq b.isLt (blocks_eq_succ hN hT)
  have := (Nat.le_div_iff_mul_le hT).mp (Nat.le_of_lt_succ hb)
  omega

/-- The current source offset, also defined at the loop exit. -/
def cursor (b : Fin (blocks N T)) (i : ℕ) : ℕ :=
  min (b.val * T + i) (N - 1)

theorem cursor_zero (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T)) :
    cursor b 0 = b.val * T := by
  have := start_lt hN hT b
  exact min_eq_left (by omega)

theorem cursor_lt (hN : 0 < N) (b : Fin (blocks N T)) (i : ℕ) :
    cursor b i < N := by
  unfold cursor
  omega

theorem cursor_address (hN : 0 < N) (b : Fin (blocks N T)) (i : Fin T) :
    cursor b i.val = (address hN b i).val := rfl

/-- The machine adds one and subtracts the carry from division by the length.
This works even for a singleton source and arbitrarily many padding slots. -/
theorem cursor_step (hN : 0 < N) (b : Fin (blocks N T)) (i : ℕ) :
    (cursor b i : ℤ) + 1 - ((cursor b i : ℤ) + 1) / (N : ℤ) =
      (cursor b (i + 1) : ℤ) := by
  rw [← Int.natCast_succ, ← Int.natCast_ediv]
  by_cases h : cursor b i + 1 < N
  · rw [Nat.div_eq_of_lt h]
    unfold cursor at *
    omega
  · have hle := cursor_lt hN b i
    have eq : (cursor b i).succ = N := by omega
    rw [eq, Nat.div_self hN]
    unfold cursor at *
    omega

/-- One block as a table of payloads. Equal values at different indices are allowed. -/
def chunk {α : Type*} (hN : 0 < N) (f : Fin N → α)
    (b : Fin (blocks N T)) (i : Fin T) : α :=
  f (address hN b i)

theorem chunk_padding {α : Type*} (hN : 0 < N) (f : Fin N → α)
    (b : Fin (blocks N T)) (i : Fin T) (past : N ≤ b.val * T + i.val) :
    chunk hN f b i = f ⟨N - 1, by omega⟩ := by
  exact congrArg f (Fin.ext (address_padding hN b i past))

/-- All scores observable by searching triples of copied blocks. -/
def copiedScores {α β γ : Type*} {A B C : ℕ}
    (x : Fin A → Fin T → α) (y : Fin B → Fin T → β) (z : Fin C → Fin T → γ)
    (score : α → β → γ → ℝ) : Set ℝ :=
  {s | ∃ a b c i j k, score (x a i) (y b j) (z c k) = s}

/-- Every score is attained in both searches, including when all three blocks
are partial. The assumptions refer only to the contents of the copied tables. -/
theorem copiedScores_eq {α β γ : Type*}
    (hN : 0 < N) (hM : 0 < M) (hK : 0 < K) (hT : 0 < T)
    (f : Fin N → α) (g : Fin M → β) (h : Fin K → γ)
    {x : Fin (blocks N T) → Fin T → α} {y : Fin (blocks M T) → Fin T → β}
    {z : Fin (blocks K T) → Fin T → γ}
    (hx : ∀ b i, x b i = chunk hN f b i)
    (hy : ∀ b i, y b i = chunk hM g b i)
    (hz : ∀ b i, z b i = chunk hK h b i) (score : α → β → γ → ℝ) :
    copiedScores x y z score = {s | ∃ i j k, score (f i) (g j) (h k) = s} := by
  ext s
  constructor
  · rintro ⟨a, b, c, i, j, k, rfl⟩
    exact ⟨address hN a i, address hM b j, address hK c k, by rw [hx, hy, hz]; rfl⟩
  · rintro ⟨i, j, k, rfl⟩
    refine ⟨blockOf hT i, blockOf hT j, blockOf hT k,
      offsetOf hT i, offsetOf hT j, offsetOf hT k, ?_⟩
    rw [hx, hy, hz, chunk, chunk, chunk, address_inverse, address_inverse, address_inverse]

/-- An original minimizer gives an attained minimum over the actual copies. -/
theorem copied_minimum {α β γ : Type*}
    (hN : 0 < N) (hM : 0 < M) (hK : 0 < K) (hT : 0 < T)
    (f : Fin N → α) (g : Fin M → β) (h : Fin K → γ)
    {x : Fin (blocks N T) → Fin T → α} {y : Fin (blocks M T) → Fin T → β}
    {z : Fin (blocks K T) → Fin T → γ}
    (hx : ∀ b i, x b i = chunk hN f b i)
    (hy : ∀ b i, y b i = chunk hM g b i)
    (hz : ∀ b i, z b i = chunk hK h b i) (score : α → β → γ → ℝ)
    (i : Fin N) (j : Fin M) (k : Fin K)
    (least : ∀ a b c, score (f i) (g j) (h k) ≤ score (f a) (g b) (h c)) :
    IsLeast (copiedScores x y z score) (score (f i) (g j) (h k)) := by
  rw [copiedScores_eq hN hM hK hT f g h hx hy hz score]
  refine ⟨⟨i, j, k, rfl⟩, ?_⟩
  rintro _ ⟨a, b, c, rfl⟩
  exact least a b c

end CVPRelease.Chunks
