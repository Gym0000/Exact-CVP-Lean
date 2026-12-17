import ExactCVP.ReleaseHeadRateTrees

/-! # Rates for actual families, with arbitrary choices of key and mode -/

namespace CVPRelease.HeadRate

open CVP.Parameters
open CVP.BinaryFiber (Maps)
open ForestLoop (Batch)
open TreeHead (Args)
open EndLeaf (Request)
open FreshForest (job prepareTime)

/-- Bundle the dependent dimensions of one invocation. The map in
the template is immaterial. -/
structure Instance where
  t : Batch
  a : Args
  D : ℕ
  c : ℕ
  q : Request t.d t.r D c
  pc : ℕ
  mode : Bool

namespace Instance

def key (x : Instance) := Maps (15*x.t.d) x.t.r

def select (x : Instance) (M : x.key) := job x.mode x.t x.a x.q x.pc M

def budget (x : Instance) := scalar (inputSize x.a x.q x.pc)

structure Valid (x : Instance) : Prop where
  full : LinearIndependent ℚ x.q.A.col
  pos : 0 < x.q.Q
  bases : Before x.a

theorem Valid.bound {x : Instance} (h : x.Valid) :
    Uniform x.t x.a x.q x.pc x.mode x.budget :=
  from_input h.full h.pos h.bases _ _

end Instance

variable {F : ℕ → ℕ → Instance} {ρ : ℝ}

/-- Rate zero on the original numerical inputs, plus arbitrary
finite rates on the potentially large natural words. -/
structure Rates (F : ℕ → ℕ → Instance) : Prop where
  ambient : HasRate (fun n L => (F n L).D) 0
  rank : HasRate (fun n L => (F n L).t.n) 0
  orig : HasRate (fun n L => (F n L).q.nOrig) 0
  index : HasRate (fun n L => (F n L).q.i) 0
  level : HasRate (fun n L => (F n L).q.J) 0
  inner : HasRate (fun n L => (F n L).a.j) 0
  wire : HasRate (fun n L => LevelBits.inputWidth (F n L).q.A (F n L).q.t) 0
  scale : HasRate (fun n L => ScalarBounds.ratBits (F n L).q.Q) 0
  words : HasRate (fun n L => EndLeaf.childWidth (F n L).q.base) 0
  length : ∃ r, HasRate (fun n L => (F n L).q.xs.length) r
  marks : ∃ r, HasRate (fun n L => (F n L).a.k) r
  cursor : ∃ r, HasRate (fun n L => (F n L).a.p) r
  cap : ∃ r, HasRate (fun n L => (F n L).a.cap) r
  used : ∃ r, HasRate (fun n L => (F n L).a.used) r
  concat : ∃ r, HasRate (fun n L => (F n L).a.concat) r
  left : ∃ r, HasRate (fun n L => (F n L).a.remaining) r
  code : ∃ r, HasRate (fun n L => (F n L).pc) r

theorem bits_rate {f : Cost} (h : ∃ r, HasRate f r) :
    HasRate (fun n L => ScalarBounds.bits (f n L)) 0 := by
  obtain ⟨r,hr⟩ := h
  simp only [ScalarBounds.bits_eq_size]
  exact LinkRate.addressBits_rate hr

theorem Rates.reader (h : Rates F) : HasRate (fun n L => readerSize (F n L).q) 0 := by
  have a := (((h.ambient.add h.rank).add h.orig).add h.index).add h.level
  have b := (a.add (LinkRate.succ_rate le_rfl h.wire)).add (LinkRate.succ_rate le_rfl h.scale)
  exact (b.add (bits_rate h.length)).add (LinkRate.succ_rate le_rfl h.words)

theorem Rates.site (h : Rates F) : HasRate (fun n L => siteSize (F n L).a (F n L).pc) 0 := by
  have a := ((h.inner.add (bits_rate h.marks)).add (bits_rate h.cursor)).add (bits_rate h.cap)
  exact (((a.add (bits_rate h.used)).add (bits_rate h.concat)).add
    (bits_rate h.left)).add (bits_rate h.code)

theorem Rates.budget (h : Rates F) : HasRate (fun n L => (F n L).budget) 0 :=
  scalar_rate (h.reader.add h.site)

/-- Direct statements about the original expressions. The common
dominating function is chosen before the maps and leaf indices. -/
theorem Rates.actual (h : Rates F) (ok : ∀ n L, (F n L).Valid) :
    HasRate (fun n L => prepareTime (t := (F n L).t) (F n L).mode (F n L).a
      (F n L).q (F n L).pc) 0 ∧
    ∀ M : ∀ n L, (F n L).key,
      let J := fun n L => (F n L).select (M n L)
      HasRate (fun n L => (J n L).W.width) 0 ∧
      HasRate (fun n L => (J n L).H) 0 ∧ HasRate (fun n L => (J n L).Y) 0 ∧
      HasRate (fun n L => (J n L).R) 0 ∧ HasRate (fun n L => (J n L).q.reader.count) 0 ∧
      HasRate (fun n L => (J n L).dst - (F n L).a.p) 0 ∧
      HasRate (fun n L => (J n L).dst.size) 0 ∧ HasRate (fun n L => (J n L).stop.size) 0 ∧
      ∀ i : Cost, (∀ n L, i n L ≤ (J n L).k) →
        HasRate (fun n L => leafRadius (J n L) (i n L)) 0 := by
  have z := h.budget
  refine ⟨z.mono (fun n L => (ok n L).bound.time),?_⟩
  intro M J
  have w (n L : ℕ) : Limits (F n L).t (F n L).a (J n L) (F n L).budget :=
    (ok n L).bound.keys _
  exact ⟨z.mono (fun n L => (w n L).width),z.mono (fun n L => (w n L).field),
    z.mono (fun n L => (w n L).child),z.mono (fun n L => (w n L).radius),
    z.mono (fun n L => (w n L).tape),z.mono (fun n L => by
      have := (w n L).destination
      omega),z.mono (fun n L => (w n L).dstBits),z.mono (fun n L => (w n L).stopBits),
    fun i hi => z.mono (fun n L => (w n L).each _ (hi n L))⟩

/-- The raw increment and the existing LeafBatch prices may carry
the exponent of k. The head itself has already been charged at zero. -/
theorem Rates.linear (h : Rates F) (ok : ∀ n L, (F n L).Valid) (hr : 0 ≤ ρ)
    (hk : HasRate (fun n L => (F n L).a.k) ρ) (M : ∀ n L, (F n L).key) :
    let J := fun n L => (F n L).select (M n L)
    HasRate (fun n L => (J n L).stop - (F n L).a.p) ρ ∧
    HasRate (fun n L => (J n L).ticks) ρ ∧ HasRate (fun n L => (J n L).time) ρ := by
  intro J
  have tick := LinkRate.scale_rate LeafBatch.tickFactor (Poly.power_rate h.budget 5)
  have clock := LinkRate.scale_rate LeafBatch.timeFactor (Poly.power_rate h.budget 21)
  have count := LinkRate.succ_rate hr hk
  refine ⟨((h.budget.raise hr).add (LinkRate.mul_zero_rate hk h.rank)).mono ?_,
    (LinkRate.mul_zero_rate count tick).mono ?_,(LinkRate.mul_zero_rate count clock).mono ?_⟩
  · intro n L
    have top : (J n L).stop ≤ (F n L).a.p + (F n L).budget + (F n L).a.k*(F n L).t.n :=
      ((ok n L).bound.keys (M n L)).top
    omega
  · intro n L
    have p := (J n L).polynomial
    exact (p.1.trans p.2.2.1).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (((ok n L).bound.keys (M n L)).radius) 5)))
  · intro n L
    have p := (J n L).polynomial
    exact (p.2.1.trans p.2.2.2).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (((ok n L).bound.keys (M n L)).radius) 21)))

#print axioms Instance.key
#print axioms Instance.select
#print axioms Instance.budget
#print axioms Instance.Valid.bound
#print axioms bits_rate
#print axioms Rates.reader
#print axioms Rates.site
#print axioms Rates.budget
#print axioms Rates.actual
#print axioms Rates.linear

end CVPRelease.HeadRate
