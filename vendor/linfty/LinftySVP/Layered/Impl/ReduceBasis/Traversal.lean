module

public import LinftySVP.Layered.Impl.Kit

@[expose] public section


/-! Bounded descent through an array. The body is responsible for physically
decrementing the counter and reestablishing the memory invariant. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis
open Algorithm Structured Kit

theorem addressWidth {w : Window} {x : ℕ} (h : x ≤ w.hi) :
    bits (x : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp [Window.env]; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis
