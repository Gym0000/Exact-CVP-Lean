import ExactCVP.ReleaseMixedRadixPrepared

/-!
# Uniform rates restricted to the exceptional ranks

The guard is evaluated on the original rank. Only functions of that rank
are absorbed into a constant. The row count and every input-dependent width
remain explicit. The closure lemmas also apply with variable per-cell costs.
-/

namespace CVPRelease.MixedRadix

open CVP.Parameters Filter
open Tiny (leafCount)
open ScalarBounds (bits)

def restricted (c : Schedule) (f : Cost) : Cost :=
  fun n L => if Regime.main c n then 0 else f n L

def ZeroRate (c : Schedule) (f : Cost) : Prop := HasRate (restricted c f) 0

variable {c : Schedule} {ρ δ : ℝ} {f g M W J : Cost}

theorem restricted_eq (f : Cost) {n : ℕ} (h : Regime.main c n = false) (L : ℕ) :
    restricted c f n L = f n L := by simp [restricted,h]

/-- A single constant works simultaneously for every input length.
The cutoff and the maximum are used only inside this proof. -/
theorem rank_rate (hc : Fits c ρ δ) (b : ℕ → ℕ) : ZeroRate c (fun n _ => b n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Regime.eventually_main hc)
  apply HasRate.poly ((Finset.range N).sup b) 0
  intro n L
  simp only [pow_zero, mul_one, restricted]
  split
  · exact Nat.zero_le _
  · next h =>
      exact Finset.le_sup (f := b) (Finset.mem_range.mpr (lt_of_not_ge fun hn => h (hN n hn)))

theorem ZeroRate.mono (hg : ZeroRate c g)
    (hle : ∀ n L, Regime.main c n = false → f n L ≤ g n L) : ZeroRate c f := by
  apply HasRate.mono hg
  intro n L
  cases h : Regime.main c n with
  | false => rw [restricted_eq _ h, restricted_eq _ h]; exact hle n L h
  | true => simp [restricted,h]

theorem ZeroRate.add (hf : ZeroRate c f) (hg : ZeroRate c g) :
    ZeroRate c (fun n L => f n L + g n L) := by
  apply (HasRate.add hf hg).mono
  intro n L
  unfold restricted
  split <;> simp

theorem ZeroRate.mul (hf : ZeroRate c f) (hg : ZeroRate c g) :
    ZeroRate c (fun n L => f n L * g n L) := by
  have h := HasRate.mul hf hg
  rw [zero_add] at h
  apply h.mono
  intro n L
  unfold restricted
  split <;> simp

theorem ZeroRate.const (c : Schedule) (k : ℕ) : ZeroRate c (fun _ _ => k) := by
  apply HasRate.poly k 0
  intro n L
  simp only [restricted, pow_zero, mul_one]
  split <;> omega

theorem length_rate (c : Schedule) : ZeroRate c (fun _ L => L) := by
  apply HasRate.poly 1 1
  intro n L
  simp only [restricted, pow_one, one_mul]
  split <;> omega

theorem ZeroRate.bits (hf : ZeroRate c f) : ZeroRate c (fun n L => bits (f n L)) :=
  hf.mono fun _ _ _ => by rw [ScalarBounds.bits_eq_size]; exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem ZeroRate.power (hf : ZeroRate c f) (d : ℕ) : ZeroRate c (fun n L => f n L ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact ZeroRate.const _ _
  | succ d ih => simp only [pow_succ]; exact ih.mul hf

/-- Independent weights can include bit costs of arithmetic at the current input width. -/
structure WeightRates (c : Schedule) (w : ℕ → ℕ → Weights) : Prop where
  candidate : ZeroRate c (fun n L => (w n L).candidate)
  digit : ZeroRate c (fun n L => (w n L).digit)
  centerCell : ZeroRate c (fun n L => (w n L).centerCell)
  scoreRow : ZeroRate c (fun n L => (w n L).scoreRow)
  scoreCell : ZeroRate c (fun n L => (w n L).scoreCell)
  comparison : ZeroRate c (fun n L => (w n L).comparison)

theorem weighted_rate (hc : Fits c ρ δ) (hm : ZeroRate c M) {w : ℕ → ℕ → Weights}
    (hw : WeightRates c w) : ZeroRate c (fun n L => scanWork (w n L) (M n L) n) := by
  have hn := rank_rate hc id
  have hd := hw.digit.add (hn.mul hw.centerCell)
  have hs := hw.scoreRow.add (hn.mul hw.scoreCell)
  have hv := (hw.candidate.add (hn.mul hd)).add (hm.mul hs)
  exact ((rank_rate hc leafCount).mul hv).add
    ((rank_rate hc (fun n => leafCount n - 1)).mul hw.comparison)

theorem scan_rate (hc : Fits c ρ δ) (w : Weights) :
    HasRate (restricted c (fun n L => scanWork w L n)) 0 :=
  weighted_rate hc (length_rate c) (w := fun _ _ => w)
    ⟨ZeroRate.const _ _,ZeroRate.const _ _,ZeroRate.const _ _,ZeroRate.const _ _,
      ZeroRate.const _ _,ZeroRate.const _ _⟩

/-- Coarse unit visits to all six bodies in the counted program. -/
def units : Weights := ⟨1,1,1,1,1,1⟩

theorem scanWork_eq (m n : ℕ) :
    scanWork units m n =
      leafCount n * (1 + n*(1+n) + m*(1+n)) + (leafCount n - 1) := by
  simp [scanWork,candidateWork,digitWork,rowWork,units]

theorem scanWork_mono (w : Weights) {m L : ℕ} (h : m ≤ L) (n : ℕ) :
    scanWork w m n ≤ scanWork w L n := by
  unfold scanWork candidateWork
  gcongr

theorem projection_rate (hc : Fits c ρ δ) (hm : ZeroRate c M) (hw : ZeroRate c W) :
    ZeroRate c (fun n L => ProjectionBits.poly (M n L) n (W n L)) := by
  have hn := rank_rate hc id
  have hk := rank_rate hc Nat.succ
  have hb := (hm.mul (hw.add (hn.mul hw))).add hw
  exact ((hk.mul hk).add (hk.mul (hm.add (hb.add hb)))).add (ZeroRate.const _ 1)

theorem field_rate (hc : Fits c ρ δ) (hm : ZeroRate c M) (hw : ZeroRate c W) :
    ZeroRate c (fun n L => fieldBits (M n L) n (W n L)) := by
  have hg := projection_rate hc hm hw
  have hd := (hm.add (((hm.mul hg).add hg).add ((hm.mul hw).add hw))).add (ZeroRate.const _ 1)
  exact hd.add hg

theorem increment_rate (hc : Fits c ρ δ) (hf : ZeroRate c f) :
    ZeroRate c (fun n L => increment n (f n L)) :=
  (hf.add (rank_rate hc (fun n => 2*n))).add (ZeroRate.const _ 3)

theorem path_rate (hc : Fits c ρ δ) (hf : ZeroRate c f) :
    ZeroRate c (fun n L => pathBits n (f n L)) :=
  (rank_rate hc id).mul (increment_rate hc hf)

/-- Includes the pre-division addition in the integer rounding rule. -/
def centerBits (n H : ℕ) := pathBits n H + CenterBits.dotGrowth n H + 2

theorem dot_rate (hc : Fits c ρ δ) (hf : ZeroRate c f) :
    ZeroRate c (fun n L => CenterBits.dotGrowth n (f n L)) :=
  ((hf.add ((rank_rate hc Nat.succ).mul hf)).add (rank_rate hc id)).add (ZeroRate.const _ 1)

theorem center_rate (hc : Fits c ρ δ) (hf : ZeroRate c f) :
    ZeroRate c (fun n L => centerBits n (f n L)) :=
  ((path_rate hc hf).add (dot_rate hc hf)).add (ZeroRate.const _ 2)

theorem scale_rate (hc : Fits c ρ δ) (hm : ZeroRate c M) (hw : ZeroRate c W) :
    ZeroRate c (fun n L => scaleBits (M n L) n (W n L)) :=
  (hm.mul (hw.add ((rank_rate hc id).mul hw))).add (ZeroRate.const _ 1)

theorem row_rate (hc : Fits c ρ δ) (hm : ZeroRate c M) (hw : ZeroRate c W)
    (hy : ZeroRate c f) : ZeroRate c (fun n L => rowBits (M n L) n (W n L) (f n L)) :=
  ((rank_rate hc bits).add ((hw.add (scale_rate hc hm hw)).add hy)).add (ZeroRate.const _ 1)

theorem score_rate (hc : Fits c ρ δ) (hm : ZeroRate c M) (hw : ZeroRate c W)
    (hy : ZeroRate c f) : ZeroRate c (fun n L => scoreBits (M n L) n (W n L) (f n L)) :=
  hm.bits.add ((ZeroRate.const _ 2).mul (row_rate hc hm hw hy))

theorem push_rate (hc : Fits c ρ δ) (hj : ZeroRate c J) (hy : ZeroRate c f) :
    ZeroRate c (fun n L => pushBits n (J n L) (f n L)) :=
  (rank_rate hc bits).add (hj.add hy)

#print axioms restricted
#print axioms restricted_eq
#print axioms ZeroRate.mono
#print axioms ZeroRate.add
#print axioms ZeroRate.mul
#print axioms ZeroRate.const
#print axioms ZeroRate.bits
#print axioms ZeroRate.power
#print axioms length_rate
#print axioms scanWork_eq
#print axioms scanWork_mono
#print axioms projection_rate
#print axioms increment_rate
#print axioms path_rate
#print axioms dot_rate
#print axioms scale_rate
#print axioms row_rate
#print axioms rank_rate
#print axioms weighted_rate
#print axioms scan_rate
#print axioms field_rate
#print axioms center_rate
#print axioms score_rate
#print axioms push_rate

end CVPRelease.MixedRadix
