import ExactCVP.ReleaseCachePriceSpine

/-! # Rate substitution on varying paths and logarithmic incoming addresses -/

namespace CVPRelease.CachePrice

open CVP.Parameters (Cost HasRate)
open LinkRate (addressBits_rate const_rate length_rate)
open GramCore (Data Column)
open GramRebase (cache stageWidth)
open LinftySVP.Algorithm (bits Program)
open PickScan (Fraction)
open InputBounds (W)

/-- An arbitrary selection of dimensions, data, raw words, locations and
cut at each pair of public indices. No coherence across indices is assumed. -/
structure Call where
  m : ℕ
  n : ℕ
  X : Data m n
  y : Column m
  D : ℤ
  k : ℕ
  F : ℕ
  pc : ℕ
  a : ℕ
  d : ℕ
  limit : ℕ
  seed : Fraction
  sq : Fin n → ℚ
  variance : ℚ

namespace Call

def price (c : Call) := LayerCache.price c.F c.X c.y c.D c.pc
def advance (c : Call) := LayerCache.next c.F c.m c.n c.k - c.F
def time (c : Call) :=
  SpineRAM.timeBound c.n (WindowStep.inputBits (cache c.D c.X c.y) c.seed)
    (SpineRAM.address c.a c.d c.n c.limit)
def records (c : Call) :=
  SpineRAM.top c.d (Spine.plan c.sq c.variance c.n).length - c.d

structure Fits (c : Call) (b : ℕ) : Prop where
  input : Sizes b c.X c.y c.D
  raw : Raw b c.seed
  front : c.F.size ≤ b
  pc : c.pc.size ≤ b
  base : c.a.size ≤ b
  dest : c.d.size ≤ b
  code : c.limit.size ≤ b + 9

theorem bounds {c : Call} {b : ℕ} (h : c.Fits b) :
    c.price ≤ layerFee b ∧ c.advance ≤ layerRoom b ∧
    c.time ≤ spineFee b ∧ c.records ≤ spineRoom b :=
  ⟨h.input.price h.front h.pc, (layer_next h.input.rows h.input.rank c.F c.k).2.2,
    h.input.time h.raw h.base h.dest h.code, (plan_top h.input.rank c.sq c.variance c.d).2.2.1⟩

/-- A sum of bit lengths apart from the two dimensions. Neither the
variance value nor the offset occurs in this sum. -/
def size (c : Call) :=
  c.m + c.n + ScaledWeights.basisBits c.X c.y + bits c.D +
  c.F.size + c.pc.size + c.a.size + c.d.size + c.limit.size +
  bits c.seed.num + bits c.seed.den

theorem fits (c : Call) : c.Fits c.size := by
  unfold size
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> omega

end Call

variable {B F H : Cost} {r u : ℝ}

/-- Rate zero for the four actual functions, even for unrelated path
choices and non-monotone estimates of their input sizes. -/
theorem actual_rates (hb : HasRate B 0) (c : ℕ → ℕ → Call)
    (h : ∀ n L, (c n L).Fits (B n L)) :
    HasRate (fun n L => (c n L).price) 0 ∧ HasRate (fun n L => (c n L).advance) 0 ∧
    HasRate (fun n L => (c n L).time) 0 ∧ HasRate (fun n L => (c n L).records) 0 :=
  ⟨(layerFee_rate hb).mono (fun n L => (Call.bounds (h n L)).1),
    (layerRoom_rate hb).mono (fun n L => (Call.bounds (h n L)).2.1),
    (spineFee_rate hb).mono (fun n L => (Call.bounds (h n L)).2.2.1),
    (spineRoom_rate hb).mono (fun n L => (Call.bounds (h n L)).2.2.2)⟩

/-- Independent rate hypotheses on precisely the varying inputs.
The address, PC and host length functions enter only through Nat.size. -/
theorem separate_rates (c : ℕ → ℕ → Call)
    (hm : HasRate (fun n L => (c n L).m) 0)
    (hn : HasRate (fun n L => (c n L).n) 0)
    (hx : HasRate (fun n L => ScaledWeights.basisBits (c n L).X (c n L).y) 0)
    (hd : HasRate (fun n L => bits (c n L).D) 0)
    (hf : HasRate (fun n L => (c n L).F.size) 0)
    (hp : HasRate (fun n L => (c n L).pc.size) 0)
    (ha : HasRate (fun n L => (c n L).a.size) 0)
    (ht : HasRate (fun n L => (c n L).d.size) 0)
    (hl : HasRate (fun n L => (c n L).limit.size) 0)
    (hu : HasRate (fun n L => bits (c n L).seed.num) 0)
    (hv : HasRate (fun n L => bits (c n L).seed.den) 0) :
    HasRate (fun n L => (c n L).price) 0 ∧ HasRate (fun n L => (c n L).advance) 0 ∧
    HasRate (fun n L => (c n L).time) 0 ∧ HasRate (fun n L => (c n L).records) 0 := by
  have src := ((hm.add hn).add hx).add hd
  have site := ((((src.add hf).add hp).add ha).add ht).add hl
  have all : HasRate (fun n L => (c n L).size) 0 := (site.add hu).add hv
  exact actual_rates all c fun _ _ => Call.fits _

/-- Includes the old change-of-basis representation, a computed suffix
and a freshly encoded projected wire. -/
def publicSize (L : ℕ) := fields (stageWidth L) + projectedWire L

theorem stage_poly : Poly stageWidth 41 := (Poly.scale 2 public_poly).add Poly.input

theorem publicSize_poly : Poly publicSize 123 :=
  (fields_poly.comp stage_poly).add projectedWire_poly

theorem stage_le (L : ℕ) : stageWidth L ≤ publicSize L :=
  (le_fields _).trans (Nat.le_add_right ..)

theorem wire_le (L : ℕ) : W L ≤ publicSize L :=
  le_trans (by unfold stageWidth; omega) (stage_le L)

theorem computed_le (L : ℕ) : fields (W L) ≤ publicSize L :=
  (fields_poly.mono (show W L ≤ stageWidth L by unfold stageWidth; omega)).trans
    (Nat.le_add_right ..)

/-- The last two arguments are widths. They may also be chosen as
uniform upper bounds on an entire family of placements and frontiers. -/
def allowance (L front code : ℕ) := publicSize L + front + code

theorem allowance_le (L front code : ℕ) :
    publicSize L ≤ allowance L front code ∧ front ≤ allowance L front code ∧
    code ≤ allowance L front code := by
  unfold allowance
  omega

def budget (F H : Cost) : Cost := fun n L => allowance L (F n L) (H n L)

theorem budget_rate (hf : HasRate F 0) (hh : HasRate H 0) : HasRate (budget F H) 0 :=
  ((publicSize_poly.rate length_rate).add hf).add hh

/-- In particular an exponential high frontier or host length of *any*
fixed rate still gives zero rate for the time and space increments. -/
theorem logarithmic (hf : HasRate F r) (hh : HasRate H u) :
    let b := fun n L => allowance L (F n L).size (H n L).size
    HasRate b 0 ∧ HasRate (fun n L => layerFee (b n L)) 0 ∧
    HasRate (fun n L => layerRoom (b n L)) 0 ∧
    HasRate (fun n L => spineFee (b n L)) 0 ∧
    HasRate (fun n L => spineRoom (b n L)) 0 ∧
    HasRate (fun n L => cursorBits (b n L)) 0 := by
  have h := budget_rate (addressBits_rate hf) (addressBits_rate hh)
  exact ⟨h,layerFee_rate h,layerRoom_rate h,spineFee_rate h,spineRoom_rate h,cursorBits_poly.rate h⟩

/-- The live cursor after the independently priced join batches may
be reused as a binary input to both prices. -/
theorem after_joins {c : CVP.Parameters.Schedule} {ρ δ : ℝ} (fit : CVP.Parameters.Fits c ρ δ)
    (hf : HasRate F 0) (P : Program) :
    let b := budget (JoinEnvelope.pointerBits c F) (fun _ _ => P.length.size)
    HasRate b 0 ∧ HasRate (fun n L => layerFee (b n L)) 0 ∧
    HasRate (fun n L => spineFee (b n L)) 0 := by
  have h := budget_rate (JoinEnvelope.pointerBits_rate fit hf) (const_rate P.length.size)
  exact ⟨h,layerFee_rate h,spineFee_rate h⟩

#print axioms actual_rates
#print axioms separate_rates
#print axioms publicSize_poly
#print axioms logarithmic
#print axioms after_joins

end CVPRelease.CachePrice
