import ExactCVP.ReleaseAuxRatePolynomial

/-! # The three auxiliary charges and the additive cursor increment -/

namespace CVPRelease.AuxRate

open LinftySVP.Algorithm (bits)
open GramCore (Data Column)
open GramRebase (cache)
open AuxChart (rank)
open AuxFinish (Problem)
open ForestLoop (Batch)
open HeadRate (copyPrice)

variable {m l k b f pc i j w inc : ℕ}

theorem offset (code : pc.size ≤ b) (small : j ≤ 3931) :
    (pc+j).size ≤ b+13 := by
  have := TrimRAM.size_sum pc j
  have := (Nat.size_le_size small).trans (show (3931:ℕ).size ≤ 12 by decide)
  omega

theorem next_bits (hl : l ≤ b) (hk : k ≤ b) (hf : f.size ≤ b) :
    (AuxRows.next l k f).size ≤ 4*b+5 := by
  apply (AuxRows.frontier_bits ..).trans
  unfold AuxRows.dataBits
  omega

theorem base_bits (hl : l ≤ b) (hk : k ≤ b) (hf : f.size ≤ b) :
    (AuxRows.next l k f+8).size ≤ 4*b+10 := by
  have := next_bits hl hk hf
  have := TrimRAM.size_sum (AuxRows.next l k f) 8
  have : (8:ℕ).size = 4 := by decide
  omega

theorem chart_le {X : Data m (rank l)} {y : Column m} {z : ℤ} {cut : k ≤ rank l}
    (hl : rank l ≤ b) (hk : k ≤ b) (hc : CacheLeaf.rowBits (cache z X y) cut ≤ b)
    (hf : f.size ≤ b) (code : pc.size ≤ b) :
    AuxChart.cost X y z cut f pc ≤ rows b := by
  have hp := offset code (by decide : 2 ≤ 3931)
  apply Nat.add_le_add (le_refl (copyPrice 0 2))
  simp only [AuxRows.polynomial, AuxRows.dataBits, AuxRows.fuel, Nat.pow_eq]
  gcongr

theorem transfer_le (xs : List Transfers.Link) (hw : w ≤ b) :
    Transfers.price xs w ≤ copyPrice b (xs.length+1) :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.pow_le_pow_left (Nat.add_le_add_right hw 12) 2) 28)

/-- The four scoring scalars are already covered by the empty-table
width. This uses exactly the signed words transferred by the program. -/
theorem header_le {D : Problem m l} {c : ℤ} (hm : m ≤ b) (hl : l ≤ b)
    (mat : D.matrix.size ≤ b) (tar : D.target.size ≤ b)
    (data : D.width [] ≤ b) (child : bits c ≤ b) :
    AuxPublish.width D c ≤ 9*b := by
  have d := TabSelect.dataWidth_le_iff.mp data
  have := (Setup.size_self m).trans hm
  have := (Setup.size_self l).trans hl
  have := d.rank
  have := d.scale
  have := d.numerator
  have := d.denominator
  unfold AuxPublish.width
  omega

theorem publish_le {D : Problem m l} {c : ℤ} (hm : m ≤ b) (hl : l ≤ b) (hi : i ≤ b)
    (mat : D.matrix.size ≤ b) (tar : D.target.size ≤ b)
    (data : D.width [] ≤ b) (child : bits c ≤ b)
    (hf : f.size ≤ 4*b+5) (code : (pc+12).size ≤ b+13) :
    AuxPublish.cost D f i pc c ≤ publication b := by
  have h := header_le hm hl mat tar data child
  have il := (Setup.size_self i).trans hi
  have ll := (Setup.size_self l).trans hl
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (transfer_le AuxPublish.headers h) (transfer_le AuxPublish.index il)) ?_)
    (transfer_le AuxPublish.restore child)
  simp only [AuxFinish.initClock, AuxFinish.initLimit, AuxFinish.initAddress,
    TabSelect.digits_eq, Nat.pow_eq]
  gcongr

/-- No bound on a numerical address or number of trees is needed. -/
structure Small (u : Batch) (inc b : ℕ) : Prop where
  rank : u.n ≤ b
  base : u.base.size ≤ 4*b+10
  step : inc.size ≤ b
  count : u.count.size ≤ b
  slots : u.slots.size ≤ b

variable {u : Batch}

theorem Small.cursor (h : Small u inc b) : AuxFinish.cursorBits u inc ≤ 8*b+12 := by
  have := (Setup.size_self _).trans h.rank
  obtain ⟨_,_,_,_,_⟩ := h
  simp only [AuxFinish.cursorBits, TabSelect.digits_eq]
  omega

theorem finish_poly (h : Small u inc b) (hm : m ≤ b) (hw : w ≤ b)
    (code : pc.size ≤ b+13) :
    AuxFinish.poly m u.n w m.size u.n.size u.slots.size (AuxFinish.cursorBits u inc)
      pc.size ≤ selection b := by
  have := (Setup.size_self m).trans hm
  have := (Setup.size_self _).trans h.rank
  have := h.cursor
  have := h.slots
  have := h.rank
  simp only [selection, AuxFinish.poly, TabSelect.tickPrice, TabSelect.wordBound,
    AuxFinish.rate, TabAllocate.rate, TabSelect.rate, TabSelect.dedupRate,
    TabSelect.residentRate, DistinctRows.rate, Nat.pow_eq]
  gcongr

theorem finish_le (h : Small u inc b) (hm : m ≤ b) (hw : w ≤ b)
    (code : pc.size ≤ b+13) :
    AuxFinish.completionCost u inc pc m w ≤ (u.slots+1)*selection b :=
  (AuxFinish.completion_poly ..).trans (Nat.mul_le_mul_left _ (finish_poly h hm hw code))

theorem combine {a p c slots : ℕ} (ha : a ≤ rows b) (hp : p ≤ publication b)
    (hc : c ≤ (slots+1)*selection b) : a+p+c ≤ (slots+1)*Unit b := by
  rw [Unit, Nat.mul_add]
  exact Nat.add_le_add ((Nat.add_le_add ha hp).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) hc

theorem growth_eq (u : Batch) (inc : ℕ) :
    AuxFinish.growth u inc = u.slots*(3*u.n+3) + u.count*inc := by
  unfold AuxFinish.growth TabAllocate.capacity
  ring

/-- Exact accounting starting before shared row construction. -/
theorem end_eq (u : Batch) (k f inc : ℕ) :
    AuxRows.next u.n k f + 8 + AuxFinish.growth u inc =
      f + (AuxRows.increment u.n k + 8 + u.slots*(3*u.n+3) + u.count*inc) := by
  rw [AuxRows.next_eq, growth_eq]
  omega

theorem end_le (hl : u.n ≤ b) (hk : k ≤ b) (f inc : ℕ) :
    AuxRows.next u.n k f + 8 + AuxFinish.growth u inc ≤
      f + ((u.slots+1)*Extra b + u.count*inc) := by
  rw [end_eq, Extra, Nat.mul_add (u.slots+1)]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    unfold AuxRows.increment
    gcongr
  · gcongr
    exact Nat.le_succ _

#print axioms chart_le
#print axioms publish_le
#print axioms finish_le
#print axioms end_le

end CVPRelease.AuxRate
