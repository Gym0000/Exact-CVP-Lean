import ExactCVP.ReleaseRiseSpace
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseForestArgs

/-! # Width of the actual descent records consumed by the reverse controller -/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Program State bits)
open CVPBase (gsLengthSq)
open WindowStep (inputBits)
open ScalarBounds (signedBits)

variable {m n b : ℕ} {x : Input m n} {entry : State}

/-- Only the diagonal equations are needed from the resident Gram cache.
The denominator here is the one in the cache itself. -/
def CacheFor (x : Input m n) : Prop :=
  ∀ i, let C := x.cache
    gsLengthSq x.A i = (C.entries i i : ℚ) / ((C.before i : ℚ) * (C.denominator : ℚ)^2)

theorem cacheFor_of_rep {X : GramCore.Data m n} {y : GramCore.Column m} {D : ℤ}
    (rep : GramRebase.Represents X y D x.A x.t) (full : LinearIndependent ℚ x.A.col)
    (eq : x.cache = GramRebase.cache D X y) : CacheFor x := by
  intro i
  rw [eq]
  exact (AdjCheck.ratio rep full i).2.2

theorem cacheFor_of_prepare (full : LinearIndependent ℚ x.A.col)
    (eq : x.cache = LevelReuse.prepare x.A x.t) : CacheFor x := by
  intro i
  rw [eq]
  exact (LevelReuse.raw x.t full i).2.2.2.1.symm

/-- Input widths. No condition on previously used scratch or on the old free register.
The maximum in inputBits includes both raw integer magnitudes. -/
structure Bounds (x : Input m n) (b : ℕ) : Prop where
  ambient : m ≤ b
  rank : n ≤ b
  columns : x.columns.size ≤ b
  denominator : bits x.D ≤ b
  cache : x.a.size ≤ b
  first : x.firstFree.size ≤ b
  data : inputBits x.cache x.seed ≤ b

theorem signed_eq (z : ℤ) : signedBits z = bits z + 1 := ScalarBounds.signedBits_eq _

theorem Bounds.raw (h : Bounds x b) :
    signedBits x.seed.num ≤ b+1 ∧ signedBits x.seed.den ≤ b+1 := by
  have a := h.data
  simp only [inputBits, max_le_iff] at a
  rw [signed_eq, signed_eq]
  exact ⟨Nat.succ_le_succ a.2.2.1, Nat.succ_le_succ a.2.2.2⟩

theorem Bounds.records (h : Bounds x b) : x.d.size ≤ b :=
  (Nat.size_le_size (show x.d ≤ x.firstFree from Nat.le_add_right ..)).trans h.first

/-- Covers degenerate diagonal equations as well. Only the original fields
are multiplied, with the scale charged twice. -/
theorem CacheFor.lengths (a : CacheFor x) (h : Start x entry) (i : Fin n) :
    Spine.Fits (3*inputBits x.cache x.seed) (gsLengthSq x.A i) := by
  let C := x.cache
  let F := inputBits C x.seed
  let d := C.before i * C.denominator * C.denominator
  have eq : gsLengthSq x.A i = (C.entries i i : ℚ) / (d : ℚ) := by
    rw [a i]
    simp only [d, C, Int.cast_mul, mul_assoc, pow_two]
  have hf : AdjCheck.cacheBits C ≤ F ∧ bits C.denominator ≤ F := by
    unfold F inputBits
    omega
  have fits := AdjCheck.cacheBits_le.mp hf.1
  have num : bits (C.entries i i) ≤ F := fits.diagonal i
  have den : bits d ≤ 3*F := by
    have := fits.before i
    have := LinftySVP.Random.bits_mul_le (C.before i) C.denominator
    unfold d
    exact (LinftySVP.Random.bits_mul_le _ _).trans (by omega)
  by_cases hd : d = 0
  · rw [eq, hd, Int.cast_zero, div_zero, NextNorm.fits_iff]
    have pos : 0 < F := by
      have nz : x.seed.den ≠ 0 := by
        intro hz
        have e := h.value
        rw [hz, Int.cast_zero, div_zero] at e
        exact h.variance.ne e
      exact (Nat.size_pos.mpr (Int.natAbs_pos.mpr nz)).trans_le
        (show bits x.seed.den ≤ F by unfold F inputBits; omega)
    change bits (0:ℚ).num ≤ 3*F ∧ bits ((0:ℚ).den : ℤ) ≤ 3*F
    rw [show bits (0:ℚ).num = 0 by decide, show bits ((0:ℚ).den : ℤ) = 1 by decide]
    omega
  · have z := ScalarBounds.ratBits_fraction hd eq (w := 3*F)
      (show bits (C.entries i i) ≤ 3*F by omega) den
    exact NextNorm.fits_iff.mpr (ScalarBounds.ratBits_le.mp z)

/-- The maximum really is over the two words at offsets one and two
in each individual six-word record, including record zero. -/
theorem fieldBits_eq (h : Start x entry) :
    x.fieldBits = Finset.univ.sup (fun i : Fin x.frames.length =>
      max (bits (entry.mem (SpineRAM.top x.d i.val + 1)))
        (bits (entry.mem (SpineRAM.top x.d i.val + 2)))) := by
  apply Finset.sup_congr rfl
  intro i _
  obtain ⟨_,hn,hd,_⟩ := SpineRAM.row_fields (h.output.rows i.val i.isLt)
  rw [hn,hd]
  rfl

theorem fieldBits_of_schedule {F : ℕ}
    (sc : SpineRise.Schedule (gsLengthSq x.A) x.seed x.frames F) : x.fieldBits ≤ F := by
  apply Finset.sup_le
  intro i _
  have pair := sc.fields i.val i.isLt
  exact max_le pair.num pair.den

theorem fieldBits_le (h : Start x entry) (a : CacheFor x) :
    x.fieldBits ≤ SpineRAM.fieldBound n (inputBits x.cache x.seed) :=
  fieldBits_of_schedule (SpineRise.schedule x.cache h.positive h.value h.schedule.trace (a.lengths h))

/-- An alternative when the descent itself has already been priced. -/
theorem fieldBits_of_placed {P : Program} {s : State} {L : ℕ}
    (h : Start x entry)
    (down : SpineRAM.Placed x.a x.d (gsLengthSq x.A) x.variance x.cache x.seed P s entry L) :
    x.fieldBits ≤ SpineRAM.fieldBound n (inputBits x.cache x.seed) :=
  fieldBits_of_schedule (SpineRise.descent_schedule h.positive down)

def fields (b : ℕ) := 3*b + b*(24*Nat.pow (b+2) 4 + 4*(b+2) + 4)

theorem fields_le (h : Start x entry) (a : CacheFor x) (w : Bounds x b) :
    x.fieldBits ≤ fields b := by
  refine (fieldBits_le h a).trans ?_
  have hn := w.rank
  have hs := (Setup.size_self n).trans hn
  have hf := w.data
  simp only [SpineRAM.fieldBound, fields, Nat.pow_eq]
  gcongr

#print axioms fields
#print axioms cacheFor_of_rep
#print axioms cacheFor_of_prepare
#print axioms Bounds.raw
#print axioms fieldBits_eq
#print axioms fieldBits_le
#print axioms fieldBits_of_placed
#print axioms fields_le
end CVPRelease.RisePrice
