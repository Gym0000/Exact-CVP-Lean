import ExactCVP.ReleaseWeighAllCost

/-!
# Specifications directly in terms of memory words

The score function and scale below are logical readings of the entry memory.
No normalized data need be supplied to the machine or to the caller theorem.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

/-- Only the entry descriptor, positivity and magnitude bounds. -/
structure Resident (m : Memory) (a d N b w t : ℕ) : Prop where
  precision : m 210 = (b : ℤ)
  base : m 220 = (a : ℤ)
  count : m 221 = (N : ℤ)
  destination : m 222 = (d : ℤ)
  scaleNum : 0 < m 217
  scaleDen : 0 < m 218
  scaleWidth : bits (m 217) ≤ t ∧ bits (m 218) ≤ t
  positive : ∀ i < N, 0 < m (a+2*i+1)
  sizes : ∀ i < N, bits (m (a+2*i)) ≤ w ∧ bits (m (a+2*i+1)) ≤ w

/-- The rational values named by the two fields, even for unreduced pairs. -/
def scoreAt (m : ℕ → ℤ) (a : ℕ) {N : ℕ} (i : Fin N) : ℚ :=
  Rat.divInt (m (a+2*i.val)) (m (a+2*i.val+1))

def scaleAt (m : ℕ → ℤ) : ℚ := Rat.divInt (m 217) (m 218)

variable {W : Window} {m u : Memory} {N a d b w t : ℕ} {v : Fin N → Fraction} {Q : Fraction}

theorem Inputs.read (input : Inputs m a d b v Q) :
    values v = scoreAt m a ∧ Q.value = scaleAt m := by
  constructor
  · funext i
    rw [scoreAt, input.num, input.den]
    rfl
  · rw [scaleAt, input.scaleNum, input.scaleDen]
    rfl

theorem Resident.decode (r : Resident m a d N b w t) :
    ∃ (v : Fin N → Fraction) (Q : Fraction), Inputs m a d b v Q ∧
      0 < Q.value ∧ (∀ i, fieldBits (v i) ≤ w) ∧ fieldBits Q ≤ t := by
  let v : Fin N → Fraction := fun i =>
    ⟨m (a+2*i.val), (m (a+2*i.val+1)).toNat, by have := r.positive i.val i.isLt; omega⟩
  let Q : Fraction := ⟨m 217, (m 218).toNat, by have := r.scaleDen; omega⟩
  have input : Inputs m a d b v Q :=
    ⟨⟨r.base, r.count, fun _ => rfl,
      fun i => (Int.toNat_of_nonneg (r.positive i.val i.isLt).le).symm⟩,
    ⟨r.precision, rfl, (Int.toNat_of_nonneg r.scaleDen.le).symm, r.destination⟩⟩
  refine ⟨v, Q, input, ?_, ?_, ?_⟩
  · rw [Fraction.eq]
    exact div_pos (by exact_mod_cast (show 0 < Q.num from r.scaleNum))
      (by exact_mod_cast Q.pos)
  · intro i
    have size := r.sizes i.val i.isLt
    rw [input.num, input.den] at size
    exact fieldBits_le.mpr size
  · have size := r.scaleWidth
    rw [input.scaleNum, input.scaleDen] at size
    exact fieldBits_le.mpr size

/-- Return in terms of the original signed entry words. -/
structure Materialized (m : Memory) (a d N b : ℕ) (hN : 0 < N) (u : Memory) : Prop where
  observed : ∃ i : Fin N, u 215 = m (a+2*i.val) ∧ u 216 = m (a+2*i.val+1) ∧
    scoreAt m a i = minimum (scoreAt m a) hN
  cell : ∀ i : Fin N, u (d+i.val) =
    (lookup (build (scoreAt m a) hN (scaleAt m) b) i : ℤ)

theorem Result.materialized {hN : 0 < N} (res : Result a d b v hN Q u)
    (input : Inputs m a d b v Q) : Materialized m a d N b hN u := by
  obtain ⟨j, best, least⟩ := res.best
  obtain ⟨scores, scale⟩ := input.read
  constructor
  · refine ⟨j, best.num.trans (input.num j).symm, best.den.trans (input.den j).symm, ?_⟩
    rw [← scores]
    exact least
  · rw [← scores, ← scale]
    exact res.cell

theorem resident_runs (layout : Layout W a d N) (wide : width w t b ≤ (W.env 0).width)
    (hN : 0 < N) (hb : 0 < b) (r : Resident m a d N b w t) :
    Runs W text m (ticks N b) (writes d N) (Materialized m a d N b hN) := by
  obtain ⟨_, _, input, hQ, hv, ht⟩ := r.decode
  exact (runs layout wide hN hQ hv ht hb input).result fun _ _ res => res.materialized input

-- Logical rational interpretations use Lean rational division. They are
-- specifications only. Both fixed instruction streams are checked separately.
#print axioms Fraction.value
#print axioms values
#print axioms cross
#print axioms rowNum
#print axioms rowDen
#print axioms scoreAt
#print axioms scaleAt
#print axioms resident_runs

end CVPRelease.WeighAll
