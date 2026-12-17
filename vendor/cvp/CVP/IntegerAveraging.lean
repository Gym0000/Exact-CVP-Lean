module

public import CVP.RootMatch
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Module.Pi

@[expose] public section

namespace CVP.IntegerAveraging

abbrev Vec (n : ℕ) := Fin n → ℤ

variable {n : ℕ}

def digits (k : ℕ) (x : Vec n) : Vec n :=
  fun i => x i % (k : ℤ)

def midpoint (x y : Vec n) : Vec n :=
  fun i => (x i + y i) / 2

theorem digits_eq_iff (k : ℕ) (x y : Vec n) :
    digits k x = digits k y ↔ ∃ z : Vec n, x - y = k • z := by
  constructor
  · intro h
    have hd : ∀ i, (k : ℤ) ∣ x i - y i := by
      intro i
      apply Int.modEq_iff_dvd.mp
      change y i % (k : ℤ) = x i % (k : ℤ)
      exact (congrFun h i).symm
    choose z hz using hd
    refine ⟨z, ?_⟩
    funext i
    simpa only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] using hz i
  · rintro ⟨z, hz⟩
    funext i
    have hd : (k : ℤ) ∣ x i - y i := by
      refine ⟨z i, ?_⟩
      simpa only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
        using congrFun hz i
    exact (Int.modEq_iff_dvd.mpr hd).symm

theorem midpoint_exact (x y : Vec n)
    (h : digits 2 x = digits 2 y) :
    x + y = midpoint x y + midpoint x y := by
  obtain ⟨z, hz⟩ := (digits_eq_iff 2 x y).mp h
  funext i
  have hi : x i - y i = 2 * z i := by
    simpa only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat] using congrFun hz i
  change x i + y i = (x i + y i) / 2 + (x i + y i) / 2
  omega

theorem midpoint_bounds (x y : Vec n) (i : Fin n) :
    min (x i) (y i) ≤ midpoint x y i ∧
    midpoint x y i ≤ max (x i) (y i) := by
  unfold midpoint
  omega

/-- Signed inputs with a common fine key. -/
theorem signed :
    digits 4 (fun _ : Fin 1 => (-7 : ℤ)) =
      digits 4 (fun _ : Fin 1 => (1 : ℤ)) ∧
    midpoint (fun _ : Fin 1 => (-7 : ℤ))
      (fun _ : Fin 1 => (1 : ℤ)) 0 = -3 := by
  constructor
  · funext i
    norm_num [digits]
  · norm_num [midpoint]

end CVP.IntegerAveraging
