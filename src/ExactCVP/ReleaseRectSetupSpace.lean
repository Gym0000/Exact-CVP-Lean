import ExactCVP.ReleaseRectSetupCode

/-! # Reservation and separation before the rectangular call -/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open RecoverRows (Region InputRegion)
variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}

/-- The only required separation among old inputs is the one in the
recovery interface, between the two arrays of ordered pairs. -/
structure Space (p : Bank) (n a b c d q : ℕ) : Prop where
  coeff : Region p.free p.coeff (q*n)
  mid : Region p.free p.mid (a*2)
  diff : Region p.free p.diff (b*2)
  separate : Disjoint (rg p.mid (a*2)) (rg p.diff (b*2))
  other : Region p.free p.other (c*n)
  shift : Region p.free p.shift n
  x : Region p.free p.x (a*d)
  y : Region p.free p.y (b*d)
  z : Region p.free p.z (c*d)

theorem Space.high (s : Space p n a b c d q) : 265 ≤ p.free :=
  s.shift.high.trans s.shift.start

theorem reserve {F base len : ℕ} (r : Region F base len) (n : ℕ) :
    InputRegion (F+n) base len F n :=
  ⟨⟨r.high, r.bound.trans (Nat.le_add_right ..)⟩, apart_disjoint (.inl r.bound)⟩

theorem Space.decoder (s : Space p n a b c d q) :
    RecoverRows.Layout p.decoder (p.free+n) n a b c q :=
  ⟨reserve s.coeff n, reserve s.mid n, reserve s.diff n, s.separate,
    reserve s.other n, reserve s.shift n, ⟨s.high, le_rfl⟩⟩

theorem Space.protectedRows (s : Space p n a b c d q) :
    RecoverRows.Protected (p.search n) p.decoder n a b c d :=
  ⟨reserve s.x n, reserve s.y n, reserve s.z n⟩

theorem Space.layout (s : Space p n a b c d q) :
    FullTile.Layout (p.search n) a b c d :=
  ⟨lt_of_lt_of_le (by decide) s.x.high, lt_of_lt_of_le (by decide) s.y.high,
    lt_of_lt_of_le (by decide) s.z.high, (reserve s.x n).bound,
    (reserve s.y n).bound, (reserve s.z n).bound,
    (show 258 ≤ 265 by decide).trans (s.high.trans (Nat.le_add_right ..))⟩

structure Room (W : Window) (p : Bank) (n a b c d : ℕ) : Prop where
  high : 265 ≤ W.hi
  top : p.free ≤ W.hi
  rank : n ≤ W.hi
  lenX : a ≤ W.hi
  lenY : b ≤ W.hi
  lenZ : c ≤ W.hi
  stride : d ≤ W.hi
  wide : n+1 ≤ (W.env 0).width

theorem Space.room (s : Space p n a b c d q) :
    Room (window p n a b c d) p n a b c d := by
  have := s.high
  constructor <;> simp only [window, ceiling, Window.env] <;> omega

theorem Room.addr {F l : ℕ} (rm : Room W p n a b c d)
    (r : Region p.free F l) : addressBits F ≤ (W.env 0).width :=
  address_word (r.start.trans rm.top)

theorem Room.side (rm : Room W p n a b c d) :
    bits (2 ^ exponent n : ℤ) ≤ (W.env 0).width := by
  have le : exponent n ≤ n := Nat.div_le_self ..
  have w := rm.wide
  have b : (2 ^ exponent n : ℕ).size ≤ (W.env 0).width := by rw [Nat.size_pow]; omega
  simpa using (show bits ((2 ^ exponent n : ℕ) : ℤ) ≤ (W.env 0).width from b)

#print axioms Space.decoder
#print axioms Space.protectedRows
#print axioms Space.room

end CVPRelease.RectSetup
