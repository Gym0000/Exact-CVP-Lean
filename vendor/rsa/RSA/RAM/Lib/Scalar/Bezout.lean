module

public import RSA.RAM.Lib.Scalar.Unary
public import LinftySVP.Layered.Impl.ReduceBasis.Bezout
meta import LinftySVP.Layered.Impl.ReduceBasis.Bezout

/-! The two coefficient columns follow Mathlib's `Nat.xgcdAux`, then
receive the signs of their respective operands. -/

public section

namespace RSA.RAM.Lib.Scalar

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl
open Kit
open RSA.Machine.Primitives

@[expose] def bezCore : Text := bankText% ReduceBasis.Bezout.code

theorem bezCore_eq : bezCore = ReduceBasis.Bezout.code := rfl

private theorem max_size_le {a b B : ℕ} (ha : a.size ≤ B) (hb : b.size ≤ B) :
    (max a b).size ≤ B := by
  rcases le_total a b with h | h
  · simpa only [max_eq_right h] using hb
  · simpa only [max_eq_left h] using ha

theorem bezCore_run {w : Window} {m : Memory} (x y : ℤ)
    (mx : m 20 = x) (my : m 21 = y)
    (room : 256 < w.hi) (width : zzMeter (x,y) ≤ (w.env 0).width) :
    ∃ u k, Trace w temps bezCore m u k ∧ k ≤ 22 + 30*x.natAbs.size ∧
      u 33 = (Int.gcd x y : ℤ) ∧ u 34 = Int.gcdA x y ∧ u 35 = Int.gcdB x y ∧
      bits (u 33) ≤ zzMeter (x,y) ∧ bits (u 34) ≤ zzMeter (x,y) ∧
      bits (u 35) ≤ zzMeter (x,y) := by
  let K := max 1 (max x.natAbs y.natAbs)
  have xK : x.natAbs ≤ K := (le_max_left ..).trans (le_max_right ..)
  have yK : y.natAbs ≤ K := (le_max_right ..).trans (le_max_right ..)
  have pos : 1 ≤ K := le_max_left ..
  have sizeK : K.size ≤ zzMeter (x,y) := by
    obtain ⟨wx, wy⟩ := zzMeter_width x y
    change x.natAbs.size ≤ _ at wx
    change y.natAbs.size ≤ _ at wy
    have one : (1 : ℕ).size ≤ zzMeter (x,y) := by
      change 1 ≤ x.natAbs.size + 1 + (y.natAbs.size + 1)
      omega
    exact max_size_le one (max_size_le wx wy)
  obtain ⟨u, k, steps, rate, _, g, a, b, wa, wb⟩ :=
    ReduceBasis.Bezout.run x y K mx my xK yK pos room (sizeK.trans width)
  have gcdK : Int.gcd x y ≤ K := by
    by_cases hx : x = 0
    · simpa [hx] using yK
    · exact (Int.gcd_le_natAbs_left y hx).trans xK
  have trace : Trace w temps bezCore m u k :=
    Trace.ofDirect (bezCore_eq.symm ▸ steps) (by rfl)
  refine ⟨u, k, trace, rate, g, a, b, ?_,
    (Nat.size_le_size wa).trans sizeK, (Nat.size_le_size wb).trans sizeK⟩
  rw [g]
  exact (Nat.size_le_size gcdK).trans sizeK

end RSA.RAM.Lib.Scalar
