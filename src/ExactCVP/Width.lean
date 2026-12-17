import Mathlib

namespace Pilot.Width

def scale (u n b : ℕ) := n + u.size + b + 1

/-- Cubic address allowance for the serialized K pairs, including their bit widths. -/
def ceiling (u n b : ℕ) := 1000000 * (u+1)^3 * (n+1)^2 * (b+1)^2 + 2^b

theorem aux_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

theorem width_aux (A B C D t : ℕ) (hA : A ≤ t) (hB : B ≤ t) (hC : C ≤ t) (hD : D ≤ t)
    (ht : 2 ≤ t) : 1000000 * A ^ 3 * B ^ 2 * C ^ 2 + D < t ^ 64 := by
  have h1 : t ≤ t ^ 7 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h7 : 0 < t ^ 7 := pow_pos (by omega) 7
  calc 1000000 * A ^ 3 * B ^ 2 * C ^ 2 + D
      ≤ 1000000 * t ^ 3 * t ^ 2 * t ^ 2 + t := by gcongr
    _ = 1000000 * t ^ 7 + t := by ring
    _ ≤ 1000000 * t ^ 7 + t ^ 7 := by omega
    _ < 1048576 * t ^ 7 := by omega
    _ = 2 ^ 20 * t ^ 7 := by norm_num
    _ ≤ t ^ 20 * t ^ 7 := by gcongr
    _ = t ^ 27 := by ring
    _ ≤ t ^ 64 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem width (u n b : ℕ) : (ceiling u n b).size ≤ 64 * scale u n b := by
  have hw : scale u n b = n + u.size + b + 1 := rfl
  have hu : u < 2 ^ u.size := Nat.size_le.mp le_rfl
  have hu' : 2 ^ u.size ≤ 2 ^ scale u n b := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn : n < 2 ^ n := aux_lt_two_pow n
  have hn' : 2 ^ n ≤ 2 ^ scale u n b := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : b < 2 ^ b := aux_lt_two_pow b
  have hb' : 2 ^ b ≤ 2 ^ scale u n b := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht : 2 ≤ 2 ^ scale u n b := by
    calc (2:ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ scale u n b := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.size_le, show 64 * scale u n b = scale u n b * 64 from Nat.mul_comm _ _, pow_mul]
  unfold ceiling
  exact width_aux (u + 1) (n + 1) (b + 1) (2 ^ b) (2 ^ scale u n b)
    (by omega) (by omega) (by omega) hb' ht

theorem input_pay (u n b L : ℕ) (hu : 0 < u) (hL : L ≤ 1024*(u+1)*(n+1)*(b+1)) :
    (L+1)*(2*L.size+4) ≤ 1000000 * u * (scale u n b)^3 := by
  have hw : scale u n b = n + u.size + b + 1 := rfl
  have hw0 : 0 < scale u n b := by omega
  have hus : u < 2 ^ u.size := Nat.size_le.mp le_rfl
  have hn2 : n < 2 ^ n := aux_lt_two_pow n
  have hb2 : b < 2 ^ b := aux_lt_two_pow b
  have hprod : 1024*(u+1)*(n+1)*(b+1) ≤ 2^10 * 2^u.size * 2^n * 2^b :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (by omega))
      (by omega)) (by omega)
  have hpow : 2^10 * 2^u.size * 2^n * 2^b = 2^(10 + u.size + n + b) := by ring
  have hK : 2^(10 + u.size + n + b + 1) ≤ 2^(scale u n b + 10) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK2 : 2^(10 + u.size + n + b + 1) = 2^(10 + u.size + n + b) * 2 := by ring
  have hKpos : 0 < 2^(10 + u.size + n + b) := pow_pos (by norm_num) _
  have key : ∀ X : ℕ, 0 < X → X < X * 2 := fun X hX => by omega
  have hLlt : L < 2^(scale u n b + 10) := by
    calc L ≤ 1024*(u+1)*(n+1)*(b+1) := hL
      _ ≤ 2^10 * 2^u.size * 2^n * 2^b := hprod
      _ = 2^(10 + u.size + n + b) := hpow
      _ < 2^(10 + u.size + n + b) * 2 := key _ hKpos
      _ = 2^(10 + u.size + n + b + 1) := hK2.symm
      _ ≤ 2^(scale u n b + 10) := hK
  have hsize : L.size ≤ scale u n b + 10 := Nat.size_le.mpr hLlt
  have hA : L + 1 ≤ 2050 * (u * (scale u n b)^2) := by
    have h1 : 1024*(u+1)*(n+1)*(b+1) ≤ 1024*(2*u)*(scale u n b)*(scale u n b) := by
      gcongr <;> omega
    have h2 : 1024*(2*u)*(scale u n b)*(scale u n b) = 2048 * (u * (scale u n b)^2) := by
      ring
    have h3 : 0 < u * (scale u n b)^2 := Nat.mul_pos hu (pow_pos hw0 2)
    omega
  have hB : 2 * L.size + 4 ≤ 26 * scale u n b := by omega
  calc (L+1)*(2*L.size+4)
      ≤ (2050 * (u * (scale u n b)^2)) * (26 * scale u n b) := Nat.mul_le_mul hA hB
    _ = 53300 * (u * (scale u n b)^3) := by ring
    _ ≤ 1000000 * (u * (scale u n b)^3) := Nat.mul_le_mul (by norm_num) le_rfl
    _ = 1000000 * u * (scale u n b)^3 := by ring

theorem absorb (u n b r a : ℕ) (hu : 0 < u) :
    ((u+r+1)*(n+1)*(u.size+1)*(b+1))*((ceiling u n b).size + a + 1)^2 ≤
      2*(65+a)^2 * (u+r) * (scale u n b)^5 := by
  have hw : scale u n b = n + u.size + b + 1 := rfl
  have hw1 : 1 ≤ scale u n b := by omega
  have hW := width u n b
  have h1 : u + r + 1 ≤ 2 * (u + r) := by omega
  have h2 : n + 1 ≤ scale u n b := by omega
  have h3 : u.size + 1 ≤ scale u n b := by omega
  have h4 : b + 1 ≤ scale u n b := by omega
  have h5 : (ceiling u n b).size + a + 1 ≤ (65 + a) * scale u n b := by
    have ha : a * 1 ≤ a * scale u n b := Nat.mul_le_mul le_rfl hw1
    have e : (65 + a) * scale u n b = 65 * scale u n b + a * scale u n b := by ring
    omega
  calc ((u+r+1)*(n+1)*(u.size+1)*(b+1))*((ceiling u n b).size + a + 1)^2
      ≤ (2*(u+r)*scale u n b*scale u n b*scale u n b)*((65+a)*scale u n b)^2 := by
        gcongr
    _ = 2*(65+a)^2 * (u+r) * (scale u n b)^5 := by ring

end Pilot.Width
