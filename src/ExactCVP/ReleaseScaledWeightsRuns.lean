import ExactCVP.ReleaseScaledWeightsScores

/-!
# The fixed weight builder on arbitrary integer arrays

The two width arguments for data and scale may differ. The only memory
premise is the actual entry descriptor and its three arrays. No score,
packed field, weight, prefix or initial accumulator is an input.
-/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib.Compose (Runs)
open GramCore (Column)
open WeighAll (Fraction)
open WeightJoin (Entry Area Raw rowBase scoreBase pairs weights sums limit writes ticks text
  pairWidth width)

variable {m h N p w e f b : ℕ} {U : Split.IntTable m h} {v : Column m}
    {Z : Split.IntTable N h} {S : ℤ} {Q : ℚ}
    {W : Window} {s : Memory}

/-- The logical word bounds are never installed as descriptors. -/
structure Bounds (U : Split.IntTable m h) (v : Column m) (Z : Split.IntTable N h)
    (S : ℤ) (Q : ℚ) (w e f : ℕ) : Prop where
  matrix : Edge.FitsTable w U
  target : Edge.Fits w v
  children : Edge.FitsTable w Z
  scale : bits S ≤ e
  variance : ScalarBounds.ratBits Q ≤ f

def inputBits (U : Split.IntTable m h) (v : Column m) (Z : Split.IntTable N h) :=
  max (WeightJoin.tableBits U) (max (WeightJoin.rowBits v) (WeightJoin.tableBits Z))

theorem input_bounds (U : Split.IntTable m h) (v : Column m) (Z : Split.IntTable N h)
    (S : ℤ) (Q : ℚ) :
    Bounds U v Z S Q (inputBits U v Z) (bits S) (ScalarBounds.ratBits Q) :=
  ⟨WeightJoin.table_bound _ (le_max_left ..),
    WeightJoin.row_bound _ ((le_max_left ..).trans (le_max_right ..)),
    WeightJoin.table_bound _ ((le_max_right ..).trans (le_max_right ..)), le_rfl, le_rfl⟩

theorem Bounds.num (size : Bounds U v Z S Q w e f) (i : Fin N) :
    bits (numerator U v (Z i)) ≤ ScoreRAM.scoreWidth w m h := by
  rw [← score_eq]
  exact ScoreRAM.score_bits size.matrix size.target (size.children i)

theorem Bounds.fields (size : Bounds U v Z S Q w e f) (hs : 0 < S) (i : Fin N) :
    WeighAll.fieldBits (fractions U v Z S i) ≤ pairWidth w m h e := by
  apply WeighAll.fieldBits_le.mpr
  rw [fraction_num]
  refine ⟨(size.num i).trans (le_max_left ..), ?_⟩
  change bits ((fractions U v Z S i).den : ℤ) ≤ _
  rw [denominator U v Z hs]
  exact (WeightJoin.square_bits size.scale).trans (le_max_right ..)

/-- Run the existing setup and integer scorer, retaining both physical pointers. -/
theorem score_run (pos : 0 < N) (high : 258 ≤ p)
    (top : limit (scoreBase p m h N) N ≤ W.hi)
    (size : Bounds U v Z S Q w e f) (wide : ScoreRAM.scoreWidth w m h ≤ (W.env 0).width)
    (entry : Entry p U v Z S Q b s) :
    Runs W WeightJoin.prepare s (11 + ScoreRAM.tableTicks N m h)
      (WeightJoin.prepareWrites (scoreBase p m h N) N) (fun u =>
        u 224 = (rowBase p m h : ℤ) ∧ u 216 = (scoreBase p m h N : ℤ) ∧
        Raw (scoreBase p m h N) (fractions U v Z S) u) := by
  have lay := WeightJoin.score_layout high top
  apply (WeightJoin.start_run high top pos entry).seq
  rintro u _ ⟨args, ptr⟩
  apply (ScoreRAM.table_run lay args size.matrix size.target size.children wide).result
  intro z fr cells
  have lo := lay.outHigh
  refine ⟨(fr 224 (by rw [ScoreRAM.mem_tableWrites]; omega)).trans ptr,
    (fr 216 (by rw [ScoreRAM.mem_tableWrites]; omega)).trans args.args.dest, ?_⟩
  intro i
  rw [fraction_num, ← score_eq]
  exact cells.values i

/-- All five output words per ID coexist with the entry data. -/
structure Result (p : ℕ) (U : Split.IntTable m h) (v : Column m) (Z : Split.IntTable N h)
    (S : ℤ) (Q : ℚ) (b : ℕ) (pos : 0 < N) (s : Memory) : Prop where
  positive : 0 < S
  entry : Entry p U v Z S Q b s
  rowPtr : s 224 = (rowBase p m h : ℤ)
  raw : Raw (scoreBase p m h N) (fractions U v Z S) s
  built : let o := scoreBase p m h N
          WeighAll.FullResult (pairs o N) (weights o N) (sums o N) b
            (fractions U v Z S) pos (Fraction.ofRat Q) s

/-- A deterministic composition in any sufficiently large caller window. -/
theorem runs (hs : 0 < S) (pos : 0 < N) (hq : 0 < Q) (hb : 0 < b) (high : 258 ≤ p)
    (top : limit (scoreBase p m h N) N ≤ W.hi)
    (size : Bounds U v Z S Q w e f) (wide : width w m h e f b ≤ W.width)
    (entry : Entry p U v Z S Q b s) :
    Runs W text s (ticks m h N b) (writes (scoreBase p m h N) N) (Result p U v Z S Q b pos) := by
  have area : Area W (scoreBase p m h N) N := ⟨(WeightJoin.score_layout high top).outHigh, top⟩
  have sw : ScoreRAM.scoreWidth w m h ≤ (W.env 0).width := by
    have small := (WeighAll.width_small (pairWidth w m h e) f b).trans wide
    have le : ScoreRAM.scoreWidth w m h ≤ pairWidth w m h e := le_max_left ..
    simp only [Window.env]
    omega
  apply (score_run pos high top size sw entry).seq
  rintro u fr ⟨ptr, base, raw⟩
  have kept := entry.keep high (fr.mono (WeightJoin.prepare_sub ..))
  apply (WeightJoin.finish_run area kept.header base raw (denominator U v Z hs)
    pos hq hb size.scale size.variance (size.fields hs) wide).result
  rintro z g ⟨nums, built⟩
  exact ⟨hs, entry.keep high (fr.union_trans g), (WeightJoin.keep_ptr area g).trans ptr,
    nums, built⟩

#print axioms inputBits
#print axioms input_bounds
#print axioms Bounds.num
#print axioms Bounds.fields
#print axioms score_run
#print axioms runs

end CVPRelease.ScaledWeights
