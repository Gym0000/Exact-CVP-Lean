import ExactCVP.ReleaseTinyChooseContract

/-!
# A per-leaf polynomial with no table length parameter

The scorer is charged using the larger of the two physical endpoints.
The leaf count occupies only quadratically many bits in the rank, so even
the endpoint lengths can be bounded using just the starting addresses.
-/

namespace CVPRelease.TinyChoose

open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main.Impl.Kit (Span)
open Spec (Basis)
open Split (IntTable)
open Edge (Fits FitsTable)
open ScoreRAM (Returned window)

variable {m n k p q a out w : ℕ} {A : Basis m n} {t : Fin m → ℚ} {e : ℤ}
  {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n}
  {P : LinftySVP.Algorithm.Program} {x : LinftySVP.Algorithm.State}

/-- A polynomial only in dimensions, payload width, and lengths of the
score base and entry PC. The other bases are below the score base. -/
def perLeaf (m n w outBits pcBits : ℕ) : ℕ :=
  let d := outBits + pcBits + n*(n+2) + 8
  (m*(10*n+17)+35) * (1 + 3*d + Nat.pow (4*w + 2*n + m + d + 6) 2)

theorem endpoint_bits (order : Ordered A t Z) (out pc : ℕ) :
    (max (out+k) (pc+71)).size ≤ out.size + pc.size + n*(n+2) + 8 := by
  have hk : k.size ≤ 1+n*(n+2) := by
    rw [order.count]
    refine (MixedRadix.count_size n).trans ?_
    unfold MixedRadix.codeBits
    gcongr
    omega
  let d := out.size + pc.size + n*(n+2) + 7
  have ho : (out+k).size ≤ d+1 := ScalarBounds.size_add (by unfold d; omega) (by unfold d; omega)
  have small : (71 : ℕ).size = 7 := by decide
  have hp : (pc+71).size ≤ d+1 := ScalarBounds.size_add (by unfold d; omega) (by unfold d; omega)
  rcases le_total (out+k) (pc+71) with h | h
  · rw [max_eq_right h]
    exact hp
  · rw [max_eq_left h]
    exact ho

theorem charge_le (order : Ordered A t Z) (out pc : ℕ) {v : ℕ} (hw : v ≤ w) :
    charge (out+k) (pc+71) v m n k ≤ k * perLeaf m n w out.size pc.size := by
  have ha := endpoint_bits order out pc
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [charge_eq]
  unfold perLeaf
  dsimp only
  rw [show ∀ z : ℕ, Nat.pow z 2 = z^2 from fun _ => rfl]
  gcongr

/-- Any common upper bound on the three signed input widths can be
substituted in the polynomial. There is no need to bound scratch data. -/
theorem priced (scale : Scaled A t X y e) (order : Ordered A t Z)
    (l : Layout p q a out m n k) (h : Handoff p q a out X y Z x.mem)
    (hx : FitsTable w X) (hy : Fits w y) (hz : FitsTable w Z)
    (live : x.halted = false) (code : At P x.pc (program x.pc)) :
    let v := measured x.mem p q a m n k
    ∃ b, Returned (out+k) (x.pc+71) v m n P x b 71 (ticks m n k) (budget m n k) (writes out k) ∧
      Span (window (out+k) v m n) (x.pc+71) P x b (ticks m n k) ∧
      Result p q a out v A t e X y Z x.mem b.mem ∧ PrefixSafe P x p q a out X y Z ∧
      b.time ≤ x.time + k * perLeaf m n w out.size x.pc.size := by
  obtain ⟨b, ret, span, res, _, safe, cost⟩ := from_memory scale order l h live code
  have hw := h.width_iff.mpr ⟨hx, hy, hz⟩
  exact ⟨b, ret, span, res, safe,
    cost.trans (Nat.add_le_add_left (charge_le order out x.pc hw) _)⟩

#print axioms perLeaf
#print axioms endpoint_bits
#print axioms charge_le
#print axioms priced

end CVPRelease.TinyChoose
