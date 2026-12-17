import ExactCVP.ReleaseWeighAllEqual

/-!
# Unequal denominators, unreduced inputs, and cutoff equality

The first score has the more negative numerator but is greater than the
second score. At precision two it is exactly at the cutoff. The two negative
minima have different encodings. The last score is strictly above cutoff.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

namespace Boundary

def scores (i : Fin 4) : Fraction :=
  if i.val = 0 then ⟨-2, 9, by decide⟩ else
  if i.val = 1 then ⟨-1, 3, by decide⟩ else
  if i.val = 2 then ⟨-2, 6, by decide⟩ else ⟨1, 2, by decide⟩

def scale : Fraction := ⟨2, 36, by decide⟩

def sampleTable := build (values scores) (by decide) scale.value 2

theorem compares : (scores 0).num < (scores 1).num ∧
    (scores 1).value < (scores 0).value ∧
    (scores 1).value = (scores 2).value ∧
    rowNum (scores 0) (scores 1) scale = 2 * rowDen (scores 0) (scores 1) scale ∧
    2 * rowDen (scores 3) (scores 1) scale < rowNum (scores 3) (scores 1) scale := by decide

theorem minimum_eq : minimum (values scores) (by decide) = (scores 1).value := by decide

theorem sample_cells :
    lookup sampleTable 0 = 0 ∧ lookup sampleTable 1 = 4 ∧
    lookup sampleTable 2 = 4 ∧ lookup sampleTable 3 = 0 := by
  let h : 0 < (4 : ℕ) := by decide
  have pos : 0 < scale.value := by decide
  exact ⟨IntegerTable.lookup_cutoff (values scores) h scale.value 2 (by decide) 0 (by decide),
    IntegerTable.lookup_min (values scores) h scale.value 2 pos 1 minimum_eq,
    IntegerTable.lookup_min (values scores) h scale.value 2 pos 2
      (minimum_eq.trans compares.2.2.1),
    IntegerTable.lookup_cutoff (values scores) h scale.value 2 (by decide) 3 (by decide)⟩

theorem weights_eq : weights sampleTable = [0, 4, 4, 0] := by
  obtain ⟨a, b, c, d⟩ := sample_cells
  change [lookup sampleTable 0, lookup sampleTable 1, lookup sampleTable 2,
    lookup sampleTable 3] = _
  rw [a, b, c, d]

/-- Weight array immediately below the scores and cumulative array immediately
above. Its exclusive end is exactly the memory limit. -/
theorem adjacent : FullLayout (window 274 4 6 2) 262 258 270 4 :=
  ⟨⟨⟨by decide, by decide⟩, by decide, Or.inr le_rfl, by decide⟩,
    by decide, Or.inl le_rfl, Or.inl (by decide), le_rfl⟩

theorem overlaps (W : Window) : ¬ Layout W 262 259 4 ∧ ¬ FullLayout W 262 258 269 4 := by
  constructor
  · intro h
    have := h.separated
    unfold apart at this
    omega
  · intro h
    have := h.srcApart
    unfold apart at this
    omega

/-- Nothing is assumed about an old destination, the minimum, the Gaussian
scratch region, register 25 or any other unlisted word. -/
theorem mixed_run {m : Memory} (input : Inputs m 262 258 2 scores scale) (addr : m 223 = 270) :
    Runs (window 274 4 6 2) fullText m 3919 (fullWrites 258 270 4)
      (fun u => u 258 = 0 ∧ u 259 = 4 ∧ u 260 = 4 ∧ u 261 = 0 ∧
        u 270 = 0 ∧ u 271 = 4 ∧ u 272 = 8 ∧ u 273 = 8 ∧ u 25 = 8 ∧
        u 257 = m 257 ∧ u 274 = m 274) := by
  have size (i : Fin 4) : fieldBits (scores i) ≤ 4 := by fin_cases i <;> decide
  have cert := full_runs adjacent le_rfl (by decide) (by decide : 0 < scale.value)
    size (by decide) (by decide) input addr
  apply cert.result
  intro u fr out
  obtain ⟨a, b, c, d⟩ := sample_cells
  have weight (i : Fin 4) : u (258+i.val) = (lookup sampleTable i : ℤ) := out.table.cell i
  have sums (i : Fin 4) :
      u (270+i.val) = (((weights sampleTable).take (i.val+1)).sum : ℤ) := out.cell i
  rw [weights_eq] at sums
  refine ⟨(weight 0).trans (by rw [a]; rfl), (weight 1).trans (by rw [b]; rfl),
    (weight 2).trans (by rw [c]; rfl), (weight 3).trans (by rw [d]; rfl),
    sums 0, sums 1, sums 2, sums 3, out.last.symm.trans (sums 3), ?_, ?_⟩
  · exact fr 257 (by simp [fullWrites])
  · exact fr 274 (by simp [fullWrites])

end Boundary

#print axioms Boundary.scores
#print axioms Boundary.scale
#print axioms Boundary.compares
#print axioms Boundary.mixed_run
#print axioms Boundary.overlaps

end CVPRelease.WeighAll
