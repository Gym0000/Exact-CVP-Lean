module

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic

/-! Ordered local IDs use alternating binary digits starting with the least significant ones. -/

public section

namespace GDD.Coins

/-- The finitely supported bit vector of an ordered pair. -/
abbrev Key := ℕ →₀ ZMod 2

/-- The first coordinate occupies the even positions and the second occupies the odd positions. -/
@[expose] def pairBit (ids : ℕ × ℕ) (k : ℕ) : ZMod 2 :=
  if (if k % 2 = 0 then ids.1 else ids.2).testBit (k / 2) then 1 else 0

@[simp] theorem pairBit_even (ids : ℕ × ℕ) (m : ℕ) :
    pairBit ids (2 * m) = if ids.1.testBit m then 1 else 0 := by
  simp [pairBit, Nat.mul_comm]

@[simp] theorem pairBit_odd (ids : ℕ × ℕ) (m : ℕ) :
    pairBit ids (2 * m + 1) = if ids.2.testBit m then 1 else 0 := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [pairBit, hmod, hdiv]

/-- A common bit-length bound `L` suffices for both IDs, using twice as many columns. -/
theorem pairBit_eq_zero_of_size_le (ids : ℕ × ℕ) {L k : ℕ}
    (h₁ : ids.1.size ≤ L) (h₂ : ids.2.size ≤ L) (hk : 2 * L ≤ k) :
    pairBit ids k = 0 := by
  have hd : L ≤ k / 2 := by omega
  have h₁' := Nat.testBit_eq_false_of_lt (Nat.size_le.mp (h₁.trans hd))
  have h₂' := Nat.testBit_eq_false_of_lt (Nat.size_le.mp (h₂.trans hd))
  by_cases hm : k % 2 = 0 <;> simp [pairBit, hm, h₁', h₂']

/-- The canonical key is fixed by the local indices alone. -/
def pairKey (ids : ℕ × ℕ) : Key where
  toFun := pairBit ids
  support := (Finset.range (2 * max ids.1.size ids.2.size)).filter fun k => pairBit ids k ≠ 0
  mem_support_toFun := by
    intro k
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hk => ⟨lt_of_not_ge fun h =>
      hk (pairBit_eq_zero_of_size_le ids (le_max_left _ _) (le_max_right _ _) h), hk⟩⟩

@[simp] theorem pairKey_apply (ids : ℕ × ℕ) (k : ℕ) : pairKey ids k = pairBit ids k := by
  rw [pairKey]
  rfl

theorem pairKey_injective : Function.Injective pairKey := by
  intro e f h
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq
    intro m
    have hd := congrArg (fun key : Key => key (2 * m)) h
    simp only [pairKey_apply, pairBit_even] at hd
    cases he : e.1.testBit m <;> cases hf : f.1.testBit m <;> simp_all
  · apply Nat.eq_of_testBit_eq
    intro m
    have hd := congrArg (fun key : Key => key (2 * m + 1)) h
    simp only [pairKey_apply, pairBit_odd] at hd
    cases he : e.2.testBit m <;> cases hf : f.2.testBit m <;> simp_all

/-- The first `K` columns contain all nonzero coordinates. -/
def SupportedIn (K : ℕ) (e : Key) : Prop := e.support ⊆ Finset.range K

theorem supportedIn_iff (K : ℕ) (e : Key) : SupportedIn K e ↔ ∀ k ≥ K, e k = 0 := by
  unfold SupportedIn
  constructor
  · intro h k hk
    by_contra he
    exact (not_lt_of_ge hk) (Finset.mem_range.mp (h (Finsupp.mem_support_iff.mpr he)))
  · intro h k he
    refine Finset.mem_range.mpr (lt_of_not_ge fun hk => ?_)
    exact Finsupp.mem_support_iff.mp he (h k hk)

/-- Use the same `L` for all IDs in the prescribed ranges, and any `K ≥ 2 * L`. -/
theorem pairKey_supportedIn (ids : ℕ × ℕ) {L K : ℕ} (h₁ : ids.1.size ≤ L)
    (h₂ : ids.2.size ≤ L) (hK : 2 * L ≤ K) : SupportedIn K (pairKey ids) := by
  rw [supportedIn_iff]
  intro k hk
  exact pairBit_eq_zero_of_size_le ids h₁ h₂ (hK.trans hk)

/-- The key used by a machine with `K` columns. -/
@[expose] def keyPrefix (K : ℕ) (e : Key) (k : Fin K) : ZMod 2 := e k

theorem keyPrefix_eq_iff {K : ℕ} {e f : Key} (he : SupportedIn K e) (hf : SupportedIn K f) :
    keyPrefix K e = keyPrefix K f ↔ e = f := by
  constructor
  · intro h
    ext k
    by_cases hk : k < K
    · exact congrFun h ⟨k, hk⟩
    · rw [(supportedIn_iff K e).mp he k (le_of_not_gt hk),
        (supportedIn_iff K f).mp hf k (le_of_not_gt hk)]
  · exact congrArg (keyPrefix K)

end GDD.Coins
