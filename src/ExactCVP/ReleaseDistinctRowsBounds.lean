import ExactCVP.ReleaseDistinctRowsMapped

/-! # Static size and polynomial resource bounds -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming addressBits → addrBits

variable {W : Window} {n d w p : ℕ} {B : Bases}

theorem gather_size : (lowered gather).size = 26 := rfl
theorem selectIDs_size : (lowered selectIDs).size = 219 := rfl
theorem mappedRows_size : (lowered mappedRows).size = 245 := rfl
theorem distinctRows_size : (lowered distinctRows).size = 248 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 248 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, distinctRows_size]

/-- Coefficient of the linear bound in the number of records, including
the initial doubling loop and all loop exits even for n = 0. -/
def rate (d w p : ℕ) := 65*((w+1)*d) + 9*d + 8*p + 95 + 6*w

theorem ticks_formula (n d w : ℕ) :
    ticks n d w = 59 + 6*w + 27*((w+1)*d) + n*(65*((w+1)*d) + 17*d + 95) := by
  rw [ticks, ticksFor, selectTicks, (PackRows.pack_rate n d w).1, gather_rate]
  unfold StableLast.ticks PackRows.keyBits
  ring

theorem ticks_le (n d w : ℕ) : ticks n d w ≤ (n+1) * rate d w d := by
  rw [ticks_formula, Nat.add_mul n 1, one_mul, Nat.add_comm (n * rate d w d)]
  unfold rate
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem mappedTicks_formula (n d w p : ℕ) :
    mappedTicks n d w p =
      56 + 6*w + 27*((w+1)*d) + n*(65*((w+1)*d) + 9*d + 8*p + 95) := by
  rw [mappedTicks, selectTicks, (PackRows.pack_rate n d w).1, gather_rate]
  unfold StableLast.ticks PackRows.keyBits
  ring

theorem mappedTicks_le (n d w p : ℕ) : mappedTicks n d w p ≤ (n+1) * rate d w p := by
  rw [mappedTicks_formula, Nat.add_mul n 1, one_mul, Nat.add_comm (n * rate d w p)]
  unfold rate
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

/-- A is the bit size of the larger of the data and code limits. The
optional additional payload width s is zero for the single-table call. -/
def wordBound (d w s A : ℕ) := w*d + d + w + s + 2*A + 2

def timeBound (n d w p s A : ℕ) :=
  (1 + 3*A + Nat.pow (wordBound d w s A + 1) 2) * ((n+1) * rate d w p)

theorem env_width {s : ℕ} (lay : Layout W B n d p)
    (sized : W.width ≤ max (width n d w) s) (L : ℕ) :
    (W.env L).width ≤ wordBound d w s (addrBits (max W.hi L)) := by
  have addr : n.size ≤ addrBits (max W.hi L) :=
    Nat.size_le_size (lay.sort.pack.count.trans (le_max_left _ _))
  simp only [width_eq, PackRows.keyBits, Nat.add_mul, one_mul] at sized
  simp only [Window.env, wordBound]
  omega

theorem time_le {s L t : ℕ} (lay : Layout W B n d p)
    (sized : W.width ≤ max (width n d w) s) (ht : t ≤ (n+1)*rate d w p) :
    W.unit L * t ≤ timeBound n d w p s (addrBits (max W.hi L)) := by
  apply Nat.mul_le_mul _ ht
  unfold Window.unit LinftySVP.Layered.price
  exact Nat.add_le_add_left (Nat.pow_le_pow_left
    (Nat.add_le_add_right (env_width lay sized L) 1) 2) _

/-- A tight choice of the payload budget suffices for both packed ID
digits and the signed keys. -/
theorem standard_cost (lay : Layout W B n d d) (sized : W.width = width n d w) (L : ℕ) :
    (W.env L).width ≤ w*d+d+w+2*addrBits (max W.hi L)+2 ∧
    W.unit L * ticks n d w ≤ timeBound n d w d 0 (addrBits (max W.hi L)) := by
  have le : W.width ≤ max (width n d w) 0 := sized.le.trans (le_max_left ..)
  exact ⟨by simpa [wordBound] using env_width lay le L, time_le lay le (ticks_le ..)⟩

theorem mapped_cost {s : ℕ} (lay : Layout W B n d p)
    (sized : W.width = max (width n d w) s) (L : ℕ) :
    (W.env L).width ≤ wordBound d w s (addrBits (max W.hi L)) ∧
    W.unit L * mappedTicks n d w p ≤ timeBound n d w p s (addrBits (max W.hi L)) :=
  ⟨env_width lay sized.le L, time_le lay sized.le (mappedTicks_le ..)⟩

#print axioms rate
#print axioms wordBound
#print axioms timeBound
#print axioms standard_cost
#print axioms mapped_cost

end CVPRelease.DistinctRows
