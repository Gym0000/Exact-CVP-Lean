import ExactCVP.ReleaseOrigMeterFields

/-!
# Addresses and price of the original table builder

The input scalar for the prefix depends on the bit lengths of addresses.
The additional cell budget for the cast uses the independent space scalar.
There is no measurement of a machine state after the descent.
-/

namespace CVPRelease.OrigMeter

open LinftySVP.Algorithm (State)
open RootReturn (Data)
open ListSpine (Entry children law variance arguments seed ceiling)
open OriginalCast (widen cut child columns rhs)
open LayerPrice (expanded cursor)

variable {m n H g G grow w v f ch pc L j b : ℕ} {D : Data m n} {s : State}
  {C : children D} {hd : 15*D.d ≤ n}

/-- The descriptor, the actual descent stack and at most n auxiliary advances. -/
def before (n grow : ℕ) := 14 + 6*(n+1) + n*grow

theorem ceiling_le (D : Data m n) (H g G grow : ℕ) :
    ceiling D H g G grow ≤ H + before n grow := by
  have len := (ListSpine.desc D H g G).length.2
  rw [ceiling, RiseLoop.Input.firstFree, SpineRAM.top]
  change H+14 + 6*(ListSpine.desc D H g G).frames.length + n*grow ≤ _
  unfold before
  omega

/-- This bound is deliberately separate from the fields of the instance. -/
structure Site (H grow pc L v : ℕ) : Prop where
  heap : H.size ≤ v
  growth : grow.size ≤ v
  label : pc.size ≤ v
  host : L.size ≤ v

def siteWidth (H grow pc L : ℕ) :=
  ScalarBounds.bits H + ScalarBounds.bits grow + ScalarBounds.bits pc + ScalarBounds.bits L

theorem site (H grow pc L : ℕ) : Site H grow pc L (siteWidth H grow pc L) := by
  simp only [siteWidth,ScalarBounds.bits_eq_size]
  constructor <;> omega

def addressWidth (n v : ℕ) := v + (14 + 6*(n+1)) + (n+v) + 2

theorem Site.frontier (loc : Site H grow pc L v) (hi : f ≤ ceiling D H g G grow) :
    f.size ≤ addressWidth n v := by
  have top := hi.trans (ceiling_le ..)
  rw [before,← Nat.add_assoc H] at top
  have base := TreeTailRate.add_bits loc.heap (Setup.size_self (14+6*(n+1)))
  have aux := ScalarBounds.size_mul (Setup.size_self n) loc.growth
  apply (Nat.size_le_size top).trans
  exact (TreeTailRate.add_bits base aux).trans (by unfold addressWidth; omega)

/-- All labels through the return, including the target of the vacant jump. -/
theorem Site.offset (loc : Site H grow pc L v) (hj : j ≤ 9537) :
    (pc+j).size ≤ v+15 :=
  TreeTailRate.add_bits loc.label ((Nat.size_le_size hj).trans
    (show (9537:ℕ).size ≤ 14 by decide))

theorem labels (pc : ℕ) :
    let s := pc+5459+760
    s = pc+6219 ∧ ForestSwitch.start s = pc+7502 ∧
    ForestSwitch.exitPC true s = pc+9537 ∧ s+1+1281 = pc+7501 := by
  intro s
  rw [ForestSwitch.end_eq, ForestSwitch.length]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The original count, chosen index and register widths before Gram expansion. -/
def operandWidth (n a w v : ℕ) :=
  readerWidth n w + a + 4 + addressWidth n v + (v+15)

def priceWidth (n a w v : ℕ) := expanded (operandWidth n a w v)

def prefixUnit (n a w v : ℕ) := LayerPrice.R (priceWidth n a w v)

/-- The actual dependent context of the list call. Its seed is fixed. -/
abbrev Context (hd : 15*D.d ≤ n) (f G : ℕ) (C : children D) :=
  OriginalCast.Room hd D.A (variance D) D.a f G C (seed D)

abbrev PrefixBounds (hd : 15*D.d ≤ n) (f g ch G : ℕ) (C : children D) (pc b : ℕ) :=
  LayerPrice.Bounds (arguments D f) (columns (widen hd) D.A D.t) (rhs D.A D.t)
    (Twice.inputDen D.A D.t) g ch (cut (widen hd) D.A (variance D)) G
    (child (widen hd) D.A (variance D) C) (seed D) (pc+5459) b

theorem pointers (h : Entry D H g G s) (lo : H+14 ≤ f) (hc : ch ≤ f) :
    g ≤ f ∧ ch ≤ f ∧ G ≤ f := by
  have base : H ≤ f := (Nat.le_add_right ..).trans lo
  exact ⟨(Nat.le_add_right ..).trans (h.lay.stop.trans base),hc,
    (Nat.le_add_right ..).trans (h.extent.trans base)⟩

/-- Each field of the LayerPrice certificate, for any allowed location
and any child base below it. No resident feed or scratch layout is needed. -/
theorem prefix_bounds (h : Entry D H g G s) (data : Fields D w)
    (loc : Site H grow s.pc L v) (mem : C ∈ (law D).support) (words : Signed C w)
    (lo : H+14 ≤ f) (hi : f ≤ ceiling D H g G grow) (hc : ch ≤ f) :
    PrefixBounds h.split f g ch G C s.pc (priceWidth n D.a w v) := by
  let u := operandWidth n D.a w v
  have sub : readerWidth n w ≤ u := by unfold u operandWidth; omega
  have growWidth : u ≤ expanded u := LayerPrice.le_expanded _
  obtain ⟨hw,idx,_,cnt⟩ := reader_bounds D w
  have small := (hw.trans sub).trans growWidth
  have pack := (data.cast (widen h.split)).mono (hw.trans sub)
  have cache := pack.cache_small (OriginalCast.represents ..)
    (OriginalCast.full_cast (B := D.A) (widen h.split) h.full)
  have nle := data.packed.rank.trans small
  have fe : f.size ≤ expanded u := (loc.frontier hi).trans
    (le_trans (by unfold u operandWidth; omega : addressWidth n v ≤ u) growWidth)
  have address {i : ℕ} (le : i ≤ f) : i.size ≤ expanded u := (Nat.size_le_size le).trans fe
  obtain ⟨glo,clo,Glo⟩ := pointers h lo hc
  have k := (OriginalCast.cut_le (widen h.split) D.A (variance D)).trans
    (pack.rank.trans growWidth)
  have shape : LayerPrice.Shape (arguments D f) m (cut (widen h.split) D.A (variance D))
      (expanded u) := by
    have d : D.d ≤ n := by have := h.split; omega
    refine ⟨pack.ambient.trans growWidth,nle,nle,d.trans nle,?_,(idx.trans sub).trans growWidth,
      ?_,k,fe,h.split⟩
    · exact (show D.a ≤ u by unfold u operandWidth; omega).trans growWidth
    · exact (show 4 ≤ u by unfold u operandWidth; omega).trans growWidth
  refine ⟨shape,pack.columns.widen growWidth,pack.denominator.trans growWidth,
    data.num.trans small,data.den.trans small,((words.cast (widen h.split)).mono small).table,
    ?_,cache,address glo,address clo,address Glo,?_⟩
  · rw [OriginalCast.child_length]
    exact ((count_bits mem).trans cnt).trans (sub.trans growWidth)
  · exact (loc.offset (j := 5459) (by decide)).trans
      ((show v+15 ≤ u by unfold u operandWidth; omega).trans growWidth)

/-- Setup and both final moves occur once. Only the weight term is scaled
by the number of children. -/
theorem prefix_split (ctx : Context hd f G C) (bounds : PrefixBounds hd f g ch G C pc b) :
    OriginalCast.prefixPrice ctx D.t g ch (pc+5459) ≤
      LayerPrice.prepare b + (C.length+1)*LayerPrice.weights b +
      (LayerPrice.move 4 (b + LayerPrice.raw b) + LayerPrice.chart b) +
      LayerPrice.move 2 (cursor b) := by
  have h := LayerPrice.prefix_split ctx bounds
  rw [← OriginalCast.child_length (widen hd) C]
  exact h

theorem prefix_le (ctx : Context hd f G C) (bounds : PrefixBounds hd f g ch G C pc b) :
    OriginalCast.prefixPrice ctx D.t g ch (pc+5459) ≤ (C.length+1)*LayerPrice.R b := by
  have h := LayerPrice.prefix_le ctx bounds
  rw [← OriginalCast.child_length (widen hd) C]
  exact h

#print axioms before
#print axioms siteWidth
#print axioms addressWidth
#print axioms operandWidth
#print axioms priceWidth
#print axioms prefixUnit
#print axioms ceiling_le
#print axioms site
#print axioms Site.frontier
#print axioms Site.offset
#print axioms labels
#print axioms pointers
#print axioms prefix_bounds
#print axioms prefix_split
#print axioms prefix_le

end CVPRelease.OrigMeter
