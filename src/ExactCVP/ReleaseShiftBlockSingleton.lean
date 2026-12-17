import ExactCVP.ReleaseShiftBlockResident

/-! # Singleton boundary, arbitrary signs and arbitrary initial scratch -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {A B C : HighBits.Edge 1} {w src base : ℕ} {m : Memory}

theorem singleton_digit (A : HighBits.Edge 1) (d : ℕ) (i j : Fin 1) :
    digit A d i j = 0 := by
  obtain ⟨a,b,att⟩ := min_attained (by decide) A
  rw [Subsingleton.elim a i, Subsingleton.elim b j] at att
  simp [digit, att]

theorem singleton_zero (A B C : HighBits.Edge 1) (i j : Fin 1) :
    (encode A B C).ab i j = 0 ∧ (encode A B C).bc i j = 0 ∧ (encode A B C).ca i j = 0 := by
  refine ⟨singleton_digit A (1^2) i j,singleton_digit B 1 i j,?_⟩
  simpa only [digit, encode, mul_one] using singleton_digit C 1 i j

theorem singleton_highest (A B C : HighBits.Edge 1) : highest (encode A B C) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [highest_le_iff]
  exact ⟨fun i j => (singleton_zero A B C i j).1.le,
    fun i j => (singleton_zero A B C i j).2.1.le,fun i j => (singleton_zero A B C i j).2.2.le⟩

/-- The highest word is zero, yet the physical height is one. All
outputs are obtained from the complete run for arbitrary singleton weights. -/
theorem singleton_run (hs : 256 < src) (hb : 256 < base) (sep : apart src 3 base 3)
    (r : Registers src base 1 m) (input : BlockABI.SignedAt m src A B C)
    (fa : Edge.FitsTable w A) (fb : Edge.FitsTable w B) (fc : Edge.FitsTable w C) :
    Runs (window src base w 1) text m (ticks w 1) (writes base 1) (fun u =>
      Result src base w A B C u ∧ u base = 0 ∧ u (base+1) = 0 ∧ u (base+2) = 0 ∧
      u 35 = 0 ∧ u 240 = 1 ∧ u 211 = 2 ∧ u 214 = 16 ∧ u 249 = 14 ∧ u 218 = 208) := by
  have full := resident_run (by decide : 0 < 1) hs hb (apart_disjoint sep)
    r.dim r.srcPtr r.basePtr input fa fb fc
  apply full.result
  intro u _ out
  have heightOne : height (encode A B C) = 1 := by rw [height,singleton_highest]; rfl
  obtain ⟨a,b,c⟩ := singleton_zero A B C 0 0
  have counts := out.outputs
  rw [heightOne] at counts
  refine ⟨out,?_,?_,?_,?_,counts.height,counts.side,counts.denom,counts.mult,counts.reps⟩
  · simpa [a] using out.encoded.1 0 0
  · simpa [b] using out.encoded.2.1 0 0
  · simpa [c] using out.encoded.2.2 0 0
  · rw [out.peak,singleton_highest]
    rfl

#print axioms singleton_run

end CVPRelease.ShiftBlock
