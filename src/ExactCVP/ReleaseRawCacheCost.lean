import ExactCVP.ReleaseRawCacheRun

/-! # Polynomial bounds including all adapter instructions and relocated jumps -/

namespace CVPRelease.RawCache

open LinftySVP.Algorithm (addressBits State Program WellFormed)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered.Main (Window)
open GramCore (Data Column)
open ScalarBounds (size_add size_mul)

/-- Twice the exact tick count. The triangular term counts the shrinking Gram batches. -/
theorem tick_rate (m n : ℕ) :
    2 * ticks m n = 43 * (n*(n+1)*(m+1)) + 36 * (n*(m+2)) + 16*m + 106 := by
  rw [ticks, Nat.mul_add, Nat.mul_add, CacheRAM.full_rate]
  ring

def tickBound (m n : ℕ) := 22 * (n*(n+1)*(m+1)) + 18 * (n*(m+2)) + 8*m + 53

theorem ticks_le (m n : ℕ) : ticks m n ≤ tickBound m n := by
  have eq := tick_rate m n
  unfold tickBound
  omega

/-- F and B are the bit lengths of the first free address and the entry PC. -/
def addressBound (m n F B : ℕ) := F + B + m + 2*n + 9

def wordBound (m n w F B : ℕ) :=
  3 * GramActual.field m n w + addressBound m n F B + 2

def priceBound (m n w F B : ℕ) :=
  1 + 3 * addressBound m n F B + (wordBound m n w F B + 1) * (wordBound m n w F B + 1)

def clockBound (m n w F B : ℕ) := priceBound m n w F B * tickBound m n

theorem dest_bits (f m n : ℕ) :
    (dest f m n).size ≤ f.size + m + 2*n + 5 := by
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : (n+1).size ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have rect := size_mul hs hm
  have sq := size_mul hn hn
  have triple := size_mul (by decide : Nat.size 3 ≤ 2) hn
  have sum : (n*n+3*n).size ≤ 2*n+2+1 :=
    size_add (sq.trans (by omega)) (triple.trans (by omega))
  have len : (CacheRAM.cells n).size ≤ 2*n+2+1+1 :=
    size_add sum ((by decide : Nat.size 1 ≤ 1).trans (by omega))
  have start : (base f m n).size ≤ f.size+m+2*n+1+1 :=
    size_add (by omega) (rect.trans (by omega))
  exact size_add (start.trans (by omega)) (len.trans (by omega))

theorem address_bits (f m n pc : ℕ) :
    addressBits (max (dest f m n) (pc+183)) ≤ addressBound m n f.size pc.size := by
  have code : (pc+183).size ≤ pc.size+8+1 :=
    size_add (by omega) ((by decide : Nat.size 183 ≤ 8).trans (by omega))
  unfold addressBound
  rcases le_total (dest f m n) (pc+183) with le | le
  · rw [max_eq_right le]
    exact code.trans (by omega)
  · rw [max_eq_left le]
    exact (dest_bits f m n).trans (by omega)

theorem unit_bounds (f m n w pc : ℕ) :
    let W := window f m n w
    (W.env (pc+183)).width ≤ wordBound m n w f.size pc.size ∧
    W.unit (pc+183) ≤ priceBound m n w f.size pc.size := by
  intro W
  have addr : addressBits (max W.hi (pc+183)) ≤ addressBound m n f.size pc.size :=
    address_bits f m n pc
  have env : (W.env (pc+183)).width ≤ wordBound m n w f.size pc.size :=
    Nat.add_le_add_right (Nat.add_le_add_left addr W.width) 2
  refine ⟨env, ?_⟩
  change 1 + 3 * addressBits (max W.hi (pc+183)) + ((W.env (pc+183)).width + 1)^2 ≤ _
  rw [priceBound, ← pow_two]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right env 1) 2)

variable {x u f m n w : ℕ} {D : ℤ} {s v : State} {P : Program} {X : Data m n} {y : Column m}

/-- The cost is for the actual execution in P. Only the optional peak bound
uses well-formedness of the starting machine state. -/
theorem polynomial (h : CacheRAM.Charged (window f m n w) P s v text 183 (ticks m n)
    (writes f m n) (Output x u f D X y w s.mem)) :
    PrefixBounds P s (ticks m n) (dest f m n) (wordBound m n w f.size s.pc.size) ∧
    v.time ≤ s.time + clockBound m n w f.size s.pc.size ∧
    (WellFormed s → v.peak ≤ s.peak + 2 * clockBound m n w f.size s.pc.size) := by
  obtain ⟨env, price⟩ := unit_bounds f m n w s.pc
  have cost := Nat.mul_le_mul price (ticks_le m n)
  exact ⟨h.bounds.mono le_rfl env, h.cost.trans (Nat.add_le_add_left cost _),
    fun wf => (h.peak wf).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 cost) _)⟩

#print axioms tickBound
#print axioms addressBound
#print axioms wordBound
#print axioms priceBound
#print axioms clockBound
#print axioms tick_rate
#print axioms ticks_le
#print axioms dest_bits
#print axioms address_bits
#print axioms unit_bounds
#print axioms polynomial

end CVPRelease.RawCache
