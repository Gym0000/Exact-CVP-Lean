import ExactCVP.ReleaseQueryRAMBoundary

/-! # Explicit polynomial budgets and a data-dependent bit bound -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

/-- Magnitude bits only. These maxima are parameters of the proof and
are never supplied to the instruction stream. -/
noncomputable def tableBits (X : Mat m n) :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => bits (X i j)

noncomputable def inputBits (e : ℤ) (X : Mat m n) (D : Mat n n) :=
  max (bits e) (max (tableBits X) (tableBits D))

theorem tableFits (X : Mat m n) : FitsTable (tableBits X) X := by
  intro i j
  exact (Finset.le_sup (f := fun a => bits (X i a)) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun a => Finset.univ.sup fun b => bits (X a b)) (Finset.mem_univ i))

theorem inputBounds (pos : 0 < e) (X : Mat m n) (D : Mat n n) :
    Bounds (inputBits e X D) e X D :=
  ⟨pos,le_max_left .., fun i j => (tableFits X i j).trans
    ((le_max_left ..).trans (le_max_right ..)), fun i j => (tableFits D i j).trans
    ((le_max_right ..).trans (le_max_right ..))⟩

def wordPoly (m n w : ℕ) := 2*w+n+m+1
def tickPoly (m n w : ℕ) := 9+m*n*(43+11*n+12*wordPoly m n w)
def wirePoly (m n w : ℕ) := tickPoly m n w + 16 + (2+2*(m*n))*(26+15*wordPoly m n w)
def pricePoly (a m n w budget : ℕ) :=
  (1+3*a+(wordPoly m n w+a+3)^2)*budget

theorem width_poly (m n w : ℕ) : width m n w ≤ wordPoly m n w := by
  have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold width wordPoly
  omega

theorem ticks_poly (m n w : ℕ) : ticks m n w ≤ tickPoly m n w := by
  rw [ticks_eq,tickPoly]
  gcongr
  exact width_poly ..

theorem wire_poly (m n w : ℕ) : wireTicks m n w ≤ wirePoly m n w := by
  change ticks m n w + (5 + (11 + 0 + (2+2*(m*n))*(26+15*width m n w))) ≤ _
  have le := ticks_poly m n w
  have inc := Nat.mul_le_mul_left (2+2*(m*n))
    (Nat.add_le_add_left (Nat.mul_le_mul_left 15 (width_poly m n w)) 26)
  unfold wirePoly
  omega

theorem capacity_poly (m n w : ℕ) :
    capacity m n w ≤ (2*wordPoly m n w+2)*(2+2*(m*n))+1 := by
  rw [capacity,OutStream.capacity_stream,count]
  gcongr
  exact width_poly ..

theorem price_poly {hi pc fuel budget : ℕ} (le : fuel ≤ budget) :
    charge hi pc (width m n w) fuel ≤
      pricePoly (addressBits (max hi pc)) m n w budget := by
  rw [charge,DenomRAM.addrLen_eq,pricePoly]
  gcongr
  exact width_poly ..

/-- Both physical sizes enter the charge only through logarithms. -/
theorem address_poly (p q r m n pc : ℕ) :
    addressBits (max (high p q r m n) (pc+69)) ≤
      p.size+q.size+r.size+pc.size+2*(m*n)+n*n+70 := by
  have plus (a b : ℕ) : (a+b).size ≤ a.size+b+1 := by
    have small : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
    have h : bits ((a : ℤ)+b) ≤ a.size+b+1 :=
      LinftySVP.Algorithm.bits_add_bound _ _ (Nat.le_add_right ..)
        (small.trans (Nat.le_add_left ..))
    rw [← Nat.cast_add] at h
    exact h
  change (max (high p q r m n) (pc+69)).size ≤ _
  unfold high count
  have := plus p (m*n)
  have := plus q (n*n)
  have := plus r (2+2*(m*n))
  have := plus pc 69
  simp only [max_def]
  split_ifs <;> omega

#print axioms inputBounds
#print axioms address_poly
#print axioms price_poly

end CVPRelease.QueryRAM
