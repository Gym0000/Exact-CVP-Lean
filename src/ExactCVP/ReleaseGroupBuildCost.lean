import ExactCVP.ReleaseGroupBuildRun

/-! # Logarithmic address charges in terms of original inputs and code placement -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {L H : ℕ}

/-- A ceiling on the original dimensions, list lengths and program counters.
The old regions imply m, n, r ≤ d even for zero strides. -/
def ceiling (x : Sources) (u v L : ℕ) := max (max x.d u) (max v L)

def inputBits (x : Sources) (u v L : ℕ) := GroupSlice.magnitudeBits (ceiling x u v L)

/-- Extra room also suffices for a subsequent extraction of at most r rows. -/
def sliceSpace (r m : ℕ) := r*m + r*m + r*2

theorem Space.sizes (b : Space x u r v m n) :
    m ≤ x.d ∧ n ≤ x.d ∧ r ≤ x.d := by
  have := b.first.bound
  have := b.shift.bound
  have := b.ids.bound
  omega

theorem address_ceiling (b : Space x u r v m n) (L : ℕ) :
    max (max ((plan x r v m n).next + sliceSpace r m) v) L ≤
      32 * (ceiling x u v L * ceiling x u v L) := by
  let D := ceiling x u v L
  have hd : x.d ≤ D := (le_max_left ..).trans (le_max_left ..)
  have hv : v ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hl : L ≤ D := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨hm, hn, hr⟩ := b.sizes
  have hm' := hm.trans hd
  have hn' := hn.trans hd
  have hr' := hr.trans hd
  have square : D ≤ D*D := by
    have := b.start
    exact Nat.le_mul_of_pos_left D (by omega)
  have alloc : (plan x r v m n).next + sliceSpace r m ≤
      D + (D*(2*D+2*D+6)+D+D*D) + (D*D+D*D+D*2) := by
    rw [plan_end, space, sliceSpace]
    gcongr
  have bound : D + (D*(2*D+2*D+6)+D+D*D) + (D*D+D*D+D*2) ≤ 32*(D*D) := by
    nlinarith
  have small : D*D ≤ 32*(D*D) := by omega
  exact max_le (max_le (alloc.trans bound) (hv.trans (square.trans small)))
    (hl.trans (square.trans small))

theorem address_width (b : Space x u r v m n)
    (fit : H ≤ max ((plan x r v m n).next + sliceSpace r m) v) (L : ℕ) :
    (max H L).size ≤ 2*inputBits x u v L + 5 := by
  rw [inputBits, GroupSlice.magnitudeBits_eq]
  apply Nat.size_le.mpr
  refine (max_le_max fit (le_refl L)).trans_lt ((address_ceiling b L).trans_lt ?_)
  let D := ceiling x u v L
  have sq : D*D < 2^D.size * 2^D.size :=
    (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (Nat.two_pow_pos _))
  rw [two_mul, pow_add, pow_add, Nat.mul_comm _ (2^5)]
  exact Nat.mul_lt_mul_of_pos_left sq (by decide)

/-- Price of one instruction when a is the bit length of the input ceiling. -/
def unitBound (n w a : ℕ) := 1 + 3*(2*a+5) + Nat.pow (5*a+n+3*(w+2)+9) 2

def polynomial (m n w a : ℕ) := unitBound n w a * rate m n

def timeBound (r v m n w a : ℕ) := (r+v+1) * polynomial m n w a

theorem unit_le (b : Space x u r v m n) (L w : ℕ)
    (fit : H ≤ max ((plan x r v m n).next + sliceSpace r m) v) :
    (Window.mk 258 H (width u r n w) (by decide)).unit L ≤
      unitBound n w (inputBits x u v L) := by
  have ah := address_width b fit L
  have hu : u ≤ ceiling x u v L := (le_max_right ..).trans (le_max_left ..)
  have hr : r ≤ ceiling x u v L := b.sizes.2.2.trans ((le_max_left ..).trans (le_max_left ..))
  have us := Nat.size_le_size hu
  have rs := Nat.size_le_size hr
  rw [MatVec.price_eq, unitBound]
  change 1 + 3*(max H L).size + (width u r n w + (max H L).size + 2 + 1)^2 ≤ _
  apply Nat.add_le_add (by omega)
  apply Nat.pow_le_pow_left
  rw [inputBits, GroupSlice.magnitudeBits_eq] at ah ⊢
  rw [width_eq]
  omega

theorem time_le (b : Space x u r v m n) (L w : ℕ) :
    (window x u r v m n w).unit L * ticks r v m n ≤
      timeBound r v m n w (inputBits x u v L) := by
  rw [timeBound, polynomial, Nat.mul_left_comm]
  exact Nat.mul_le_mul (unit_le b L w (max_le_max (Nat.le_add_right ..) le_rfl)) (ticks_le ..)

#print axioms ceiling
#print axioms inputBits
#print axioms unitBound
#print axioms polynomial
#print axioms timeBound
#print axioms address_width
#print axioms time_le

end CVPRelease.GroupBuild
