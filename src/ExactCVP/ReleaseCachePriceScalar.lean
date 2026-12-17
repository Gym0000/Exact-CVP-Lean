import ExactCVP.ReleaseCachePriceFields

/-! # Scalar price and allocation polynomials for the two fixed texts -/

namespace CVPRelease.CachePrice

open GramCore (Data Column)
open GramRebase (cache)
open PickScan (Fraction)
open LinftySVP.Algorithm (bits)
open ScaledWeights (basisBits)

variable {m n k b a d F pc L : ℕ} {X : Data m n} {y : Column m} {D : ℤ} {p : Fraction}

/-- Substituting the same scalar in all six slots of the physical price.
Use the natural power operation directly in the executable bound. -/
def layerFee (b : ℕ) :=
  let a := LayerCache.addressPoly b b b b
  let w := LayerCache.width b b b b
  (1 + 3*a + Nat.pow (w+a+2+1) 2) * LayerCache.stepPoly b b

theorem layerFee_eq (b : ℕ) : layerFee b = LayerCache.pricePoly b b b b b b := rfl

/-- The largest reservation occurs at the zero offset. -/
def layerRoom (b : ℕ) := (b+1)*b + 2*((b+1)*b) + CacheRAM.cells b

/-- Three address widths, five rank widths and a code limit with room
for the fixed 230 instructions following the entry PC. -/
def addresses (b : ℕ) := 9*b + 41

def spineFee (b : ℕ) := SpineRAM.polynomial b b (fields b) (addresses b)

def spineRoom (b : ℕ) := 6*(b+1)

/-- Common binary bound for either returned cursor. -/
def cursorBits (b : ℕ) := 7*b + 10

theorem Sizes.price (h : Sizes b X y D) (front : F.size ≤ b) (code : pc.size ≤ b) :
    LayerCache.price F X y D pc ≤ layerFee b := by
  obtain ⟨hm, hn, hw, hd⟩ := h
  rw [layerFee_eq]
  unfold LayerCache.price LayerCache.pricePoly LayerCache.unitPoly
    WindowTable.unitPoly LayerCache.width GramActual.field LayerCache.addressPoly
    LayerCache.stepPoly LayerCache.preparePoly WindowTable.cutPoly LayerCache.cachePoly
  gcongr

theorem increment_le (hm : m ≤ b) (hn : n ≤ b) (k : ℕ) :
    LayerCache.increment m n k ≤ layerRoom b := by
  have hr := (Nat.sub_le n k).trans hn
  unfold LayerCache.increment layerRoom CacheRAM.cells
  gcongr

theorem layer_next (hm : m ≤ b) (hn : n ≤ b) (F k : ℕ) :
    F < LayerCache.next F m n k ∧ LayerCache.next F m n k ≤ F + layerRoom b ∧
    LayerCache.next F m n k - F ≤ layerRoom b := by
  have le := increment_le hm hn k
  rw [LayerCache.affine, Nat.add_sub_cancel_left]
  exact ⟨Nat.lt_add_of_pos_right (by unfold LayerCache.increment CacheRAM.cells; omega),
    Nat.add_le_add_left le _, le⟩

theorem layer_bits (hm : m ≤ b) (hn : n ≤ b) (front : F.size ≤ b) (k : ℕ) :
    (LayerCache.next F m n k).size ≤ cursorBits b := by
  have le := LayerCache.address_le F m n k 0
  refine (Nat.size_le_size ((Nat.le_add_right _ n).trans (le_max_left ..))).trans (le.trans ?_)
  rw [show Nat.size 0 = 0 from rfl, LayerCache.addressPoly, cursorBits]
  omega

theorem top_le (hn : n ≤ b) {l : ℕ} (hl : l ≤ n+1) (d : ℕ) :
    SpineRAM.top d l ≤ d + spineRoom b ∧ SpineRAM.top d l - d ≤ spineRoom b := by
  unfold SpineRAM.top spineRoom
  omega

theorem top_bits (hn : n ≤ b) {l : ℕ} (hl : l ≤ n+1) (dest : d.size ≤ b) :
    (SpineRAM.top d l).size ≤ cursorBits b := by
  have h := Setup.size_self (6*l)
  have t : (d+6*l).size ≤ d.size + (6*l).size + 1 := Clear.bits_add_le ..
  unfold SpineRAM.top cursorBits
  omega

theorem plan_top (hn : n ≤ b) (sq : Fin n → ℚ) (q : ℚ) (d : ℕ) :
    let l := (Spine.plan sq q n).length
    d + 6 ≤ SpineRAM.top d l ∧ SpineRAM.top d l ≤ d + spineRoom b ∧
      SpineRAM.top d l - d ≤ spineRoom b ∧
      (d.size ≤ b → (SpineRAM.top d l).size ≤ cursorBits b) := by
  intro l
  obtain ⟨pos,len⟩ := Spine.length_plan sq q n
  have h := top_le hn len d
  exact ⟨Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _,h.1,h.2,top_bits hn len⟩

theorem code_end (code : pc.size ≤ b) :
    (pc + 230).size ≤ b + 9 := by
  have h : (pc+230).size ≤ pc.size + (230 : ℕ).size + 1 := Clear.bits_add_le ..
  have v : (230 : ℕ).size = 8 := by decide
  omega

theorem address_le (hn : n ≤ b) (base : a.size ≤ b) (dest : d.size ≤ b)
    (code : L.size ≤ b + 9) :
    SpineRAM.address a d n L ≤ addresses b := by
  rw [SpineRAM.address_eq, addresses]
  have := Setup.size_self n
  omega

theorem time_le {w A : ℕ} (hn : n ≤ b) (hw : w ≤ fields b) (ha : A ≤ addresses b) :
    SpineRAM.timeBound n w A ≤ spineFee b := by
  have size := (Setup.size_self n).trans hn
  rw [SpineRAM.polynomial_eq]
  simp only [spineFee, SpineRAM.polynomial, Nat.pow_eq]
  gcongr

/-- Arbitrary cache and destination pointers. In particular the destination
may precede the cache, and the code limit can be the entire host length. -/
theorem Sizes.time (h : Sizes b X y D) (raw : Raw b p) (base : a.size ≤ b)
    (dest : d.size ≤ b) (code : L.size ≤ b + 9) :
    SpineRAM.timeBound n (WindowStep.inputBits (GramRebase.cache D X y) p)
      (SpineRAM.address a d n L) ≤ spineFee b :=
  time_le h.rank (h.inputBits raw) (address_le h.rank base dest code)

theorem steps_le (n w A : ℕ) : SpineRAM.steps n w ≤ SpineRAM.timeBound n w A := by
  apply Nat.le_mul_of_pos_left
  omega

/-- A single numerical interface. All cuts, raw signs, plan data and code
placements are allowed. Only the binary length of F is charged. The cache
can be anywhere below that frontier. The separate time lemma also permits
the opposite physical order. -/
theorem scalar (hm : m ≤ b) (hn : n ≤ b) (hw : basisBits X y ≤ b) (hd : bits D ≤ b)
    (front : F.size ≤ b) (code : pc.size ≤ b) (len : L.size ≤ b)
    (num : bits p.num ≤ b) (den : bits p.den ≤ b) :
    let C := cache D X y
    let H := WindowStep.inputBits C p
    LayerCache.price F X y D pc ≤ layerFee b ∧
    (∀ k, LayerCache.increment m n k ≤ layerRoom b ∧
      LayerCache.next F m n k ≤ F + layerRoom b ∧
      (LayerCache.next F m n k).size ≤ cursorBits b ∧
      WindowStep.inputBits (LayerCache.current X y D k) p ≤ fields (fields b)) ∧
    H ≤ fields b ∧
    (∀ a ≤ F, SpineRAM.timeBound n H (SpineRAM.address a F n L) ≤ spineFee b ∧
      SpineRAM.timeBound n H (SpineRAM.address a F n (pc+230)) ≤ spineFee b) ∧
    ∀ (sq : Fin n → ℚ) (q : ℚ), let l := (Spine.plan sq q n).length
      SpineRAM.top F l ≤ F + spineRoom b ∧ SpineRAM.top F l - F ≤ spineRoom b ∧
      (SpineRAM.top F l).size ≤ cursorBits b := by
  have h : Sizes b X y D := ⟨hm,hn,hw,hd⟩
  have r : Raw b p := ⟨num,den⟩
  refine ⟨h.price front code, fun k => ⟨increment_le hm hn k, (layer_next hm hn F k).2.1,
    layer_bits hm hn front k, h.current r k⟩, h.inputBits r, ?_, ?_⟩
  · intro a ha
    have u := (Nat.size_le_size ha).trans front
    exact ⟨h.time r u front (len.trans (Nat.le_add_right ..)), h.time r u front (code_end code)⟩
  · intro sq q
    have u := plan_top hn sq q F
    exact ⟨u.2.1, u.2.2.1, u.2.2.2 front⟩

#print axioms layerFee
#print axioms layerFee_eq
#print axioms layerRoom
#print axioms spineFee
#print axioms spineRoom
#print axioms cursorBits
#print axioms scalar

end CVPRelease.CachePrice
