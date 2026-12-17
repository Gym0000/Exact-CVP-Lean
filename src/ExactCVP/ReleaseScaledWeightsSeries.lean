import ExactCVP.ReleaseScaledWeightsRuns

/-! # Reading all the physical fields as one series table -/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis Coeff)
open GramCore (Column)
open WeighAll (Fraction)
open WeightJoin (Entry rowBase scoreBase pairs weights sums limit writes ticks text
  width precision Shared DataBits)
open ReverseRAM (seriesTable)
open RationalChart CVPBase

variable {m h N p w e f b : ℕ} {U : Split.IntTable m h} {v : Column m}
    {Z : Split.IntTable N h} {S : ℤ} {Q : ℚ}
    {W : Window} {s : Memory} {pos : 0 < N}

namespace Result

variable (out : Result p U v Z S Q b pos s)
include out

theorem pointers :
    let o := scoreBase p m h N
    s 220 = (pairs o N : ℤ) ∧ s 221 = (N : ℤ) ∧
    s 222 = (weights o N : ℤ) ∧ s 223 = (sums o N : ℤ) ∧
    s 224 = (rowBase p m h : ℤ) ∧ s 231 = (h : ℤ) :=
  ⟨out.built.table.inputs.base, out.built.table.inputs.count, out.built.table.inputs.destination,
    out.built.address, out.rowPtr, out.entry.header.stride⟩

theorem fields (i : Fin N) :
    let o := scoreBase p m h N
    s (o+i.val) = numerator U v (Z i) ∧
    s (pairs o N+2*i.val) = numerator U v (Z i) ∧
    s (pairs o N+2*i.val+1) = S*S := by
  have num := fraction_num U v Z S i
  have hd := out.built.table.inputs
  exact ⟨(out.raw i).trans num, (hd.num i).trans num, (hd.den i).trans
    (denominator U v Z out.positive i)⟩

theorem child (i : Fin N) (j : Fin h) :
    s ((s 224).toNat+i.val*(s 231).toNat+j.val) = Z i j := by
  rw [out.rowPtr, out.entry.header.stride, Int.toNat_natCast, Int.toNat_natCast]
  exact out.entry.children i j

/-- The table built by the integer series at any positive precision. -/
theorem shared (hq : 0 < Q) :
    Shared (scoreBase p m h N) b (IntegerTable.build
      (WeighAll.values (fractions U v Z S)) pos Q b) s := by
  have cell := out.built.table.cell
  have total := out.built.total
  have cert := out.built.sums
  rw [Fraction.value_ofRat] at cell total cert
  exact ⟨cell, cert, total, out.built.last, IntegerTable.total_bounds _ pos Q b hq,
    IntegerTable.lookup_size _ pos Q b hq⟩

theorem data_bits (hq : 0 < Q) (size : Bounds U v Z S Q w e f) :
    DataBits (scoreBase p m h N) N m h w e b s := by
  have hd := WeightJoin.square_bits size.scale
  have data := (out.shared hq).data_bits
  obtain ⟨j, best, _⟩ := out.built.table.best
  refine ⟨?_, ?_, data.1, ?_⟩
  · rw [best.num, fraction_num]
    exact size.num j
  · rw [best.den, denominator U v Z out.positive]
    exact hd
  · intro i
    obtain ⟨raw, num, den⟩ := out.fields i
    rw [raw, num, den]
    exact ⟨size.num i, size.num i, hd, data.2 i⟩

end Result

variable {d r k n : ℕ} {A : Basis m (15*d+r)} {t : Fin m → ℚ}
    {xs : List (Coeff (15*d+r-k))} {ne : 0 < xs.length}
    {M : Split.IntTable m (15*d+r-k)}

/-- The same IDs index the signed scores, physical rows, weights and inclusive sums. -/
structure SeriesResult (p : ℕ) (A : Basis m (15*d+r)) (t : Fin m → ℚ) (k : ℕ)
    (xs : List (Coeff (15*d+r-k))) (ne : 0 < xs.length) (Q : ℚ) (n : ℕ)
    (M : Split.IntTable m (15*d+r-k)) (v : Column m) (S : ℤ) (s : Memory) : Prop where
  physical : Result p M v xs.get S Q (precision xs.length n) ne s
  scores : WeighAll.values (fractions M v xs.get S) = RationalReader.score A t xs.get
  shared : Shared (scoreBase p m (15*d+r-k) xs.length) (precision xs.length n)
    (seriesTable A t xs ne Q n) s

theorem Result.series (res : Result p M v xs.get S Q (precision xs.length n) ne s)
    (c : Common M v S (Projector.image A k) (projectOff A k t)) (hq : 0 < Q) :
    SeriesResult p A t k xs ne Q n M v S s := by
  have table := res.shared hq
  rw [values c] at table
  exact ⟨res, values c _, table⟩

namespace SeriesResult

variable (out : SeriesResult p A t k xs ne Q n M v S s)
include out

/-- Read the actual unreduced fraction at the returned pair pointer. -/
theorem score (i : Fin xs.length) :
    (s ((s 220).toNat+2*i.val) : ℚ) / (s ((s 220).toNat+2*i.val+1) : ℚ) =
      RationalReader.score A t xs.get i := by
  have hd := out.physical.built.table.inputs
  rw [hd.base, Int.toNat_natCast, hd.num, hd.den, Int.cast_natCast, ← out.scores,
    WeighAll.values, Fraction.eq]

theorem minimum :
    ∃ i : Fin xs.length, s 215 = numerator M v (xs.get i) ∧ s 216 = S*S ∧
      RationalReader.score A t xs.get i = Suffix.minimum (RationalReader.score A t xs.get) ne := by
  obtain ⟨i, best, least⟩ := out.physical.built.table.best
  refine ⟨i, best.num.trans (fraction_num ..),
    best.den.trans (denominator M v xs.get out.physical.positive i), ?_⟩
  rw [← out.scores]
  exact least

theorem cumulative :
    PickRow.Cumulative (seriesTable A t xs ne Q n) (s 223).toNat s := by
  rw [out.physical.built.address, Int.toNat_natCast]
  exact (PickRow.cumulative_iff _).mpr out.shared.cell

end SeriesResult

/-- This entry works for any common scale of the projected data. -/
theorem series_runs (c : Common M v S (Projector.image A k) (projectOff A k t))
    (ne : 0 < xs.length) (hq : 0 < Q) (high : 258 ≤ p)
    (top : limit (scoreBase p m (15*d+r-k) xs.length) xs.length ≤ W.hi)
    (size : Bounds M v xs.get S Q w e f)
    (wide : width w m (15*d+r-k) e f (precision xs.length n) ≤ W.width)
    (entry : Entry p M v xs.get S Q (precision xs.length n) s) :
    Runs W text s (ticks m (15*d+r-k) xs.length (precision xs.length n))
      (writes (scoreBase p m (15*d+r-k) xs.length) xs.length)
      (SeriesResult p A t k xs ne Q n M v S) :=
  (runs c.pos ne hq (WeightJoin.precision_pos ..) high top size wide entry).result
    fun _ _ res => res.series c hq

#print axioms Result.pointers
#print axioms Result.fields
#print axioms Result.child
#print axioms Result.shared
#print axioms Result.data_bits
#print axioms Result.series
#print axioms SeriesResult.score
#print axioms SeriesResult.minimum
#print axioms SeriesResult.cumulative
#print axioms series_runs

end CVPRelease.ScaledWeights
