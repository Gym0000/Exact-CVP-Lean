module

public import CVP.BlockSearch
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Bounds.Defs

@[expose] public section
namespace CVP.BlockSearch

def address {n T : ℕ} (hn : 0 < n)
    (b : Fin (blocks n T)) (j : Fin T) : Fin n :=
  ⟨min (b.val * T + j.val) (n - 1), by omega⟩

variable {n m l T : ℕ}

-- The quotient fits because (i / T + 1) * T ≤ i + T ≤ n + T - 1.
def blockOf (hT : 0 < T) (i : Fin n) : Fin (blocks n T) :=
  ⟨i.val / T, by
    change i.val / T + 1 ≤ (n + T - 1) / T
    apply (Nat.le_div_iff_mul_le hT).2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (i.val / T) T]
    have h := Nat.div_add_mod i.val T
    omega⟩

def offsetOf (hT : 0 < T) (i : Fin n) : Fin T :=
  ⟨i.val % T, Nat.mod_lt _ hT⟩

-- Quotient and remainder recover every real index before clamping.
theorem block_offset (hT : 0 < T) (i : Fin n) :
    (blockOf hT i).val * T + (offsetOf hT i).val = i.val := by
  change i.val / T * T + i.val % T = i.val
  rw [Nat.mul_comm, Nat.div_add_mod]

@[simp]
theorem address_inverse (hn : 0 < n) (hT : 0 < T) (i : Fin n) :
    address hn (blockOf hT i) (offsetOf hT i) = i := by
  apply Fin.ext
  change min ((blockOf hT i).val * T + (offsetOf hT i).val) (n - 1) = i.val
  rw [block_offset, min_eq_left (by omega)]

theorem address_surjective (hn : 0 < n) (hT : 0 < T) :
    Function.Surjective
      (fun p : Fin (blocks n T) × Fin T => address hn p.1 p.2) := by
  intro i
  exact ⟨(blockOf hT i, offsetOf hT i), address_inverse hn hT i⟩

-- Every padded position beyond the real range repeats the last entry.
theorem address_padding (hn : 0 < n)
    (b : Fin (blocks n T)) (j : Fin T) (h : n ≤ b.val * T + j.val) :
    (address hn b j).val = n - 1 := by
  exact min_eq_right (by omega)

def paddedScores (hn : 0 < n) (hm : 0 < m) (hl : 0 < l) (T : ℕ)
    (f : Fin n → Fin m → Fin l → ℝ) : Set ℝ :=
  {s | ∃ (B : Fin (blocks n T)) (C : Fin (blocks m T))
         (D : Fin (blocks l T)) (x y z : Fin T),
    f (address hn B x) (address hm C y) (address hl D z) = s}

-- Membership supplies actual placements; the lower bound covers ALL placements.
theorem transport_minimum
    (hn : 0 < n) (hm : 0 < m) (hl : 0 < l) (hT : 0 < T)
    (f : Fin n → Fin m → Fin l → ℝ)
    (i : Fin n) (j : Fin m) (k : Fin l)
    (hmin : ∀ a b c, f i j k ≤ f a b c) :
    IsLeast (paddedScores hn hm hl T f) (f i j k) := by
  constructor
  · refine ⟨blockOf hT i, blockOf hT j, blockOf hT k,
      offsetOf hT i, offsetOf hT j, offsetOf hT k, ?_⟩
    rw [address_inverse, address_inverse, address_inverse]
  · rintro s ⟨B, C, D, x, y, z, rfl⟩
    exact hmin (address hn B x) (address hm C y) (address hl D z)

theorem card_block_triples (n m l T : ℕ) :
    Fintype.card
      (Fin (blocks n T) × Fin (blocks m T) × Fin (blocks l T)) =
    blocks n T * blocks m T * blocks l T := by
  simp [Fintype.card_prod, Nat.mul_assoc]

end CVP.BlockSearch
