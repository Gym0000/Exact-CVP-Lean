import ExactCVP.ReleaseScheduleRAMMachine

/-! # Widths for all counts, products, and mixed-radix digits -/
namespace CVPRelease.ScheduleRAM

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Layered.Main
open FullTile (Locations)
open VerifyBlock (bitCount bitCount_eq)
open WalkFinish (product_size)

/-- The sum of three input bit lengths covers the product of the three
ceilings. Neither the schedule nor a unary copy of its length is needed. -/
def indexWidth (a b c : ℕ) := bitCount a + bitCount b + bitCount c

def prologueWidth (l : Locations) (a b c d T : ℕ) :=
  indexWidth a b c + bitCount d + bitCount T + bitCount l.x + bitCount l.y + bitCount l.z

def epilogueWidth (a b c f : ℕ) := indexWidth a b c + bitCount f

theorem indexWidth_eq (a b c : ℕ) : indexWidth a b c = a.size + b.size + c.size := by
  simp only [indexWidth,bitCount_eq]
  rfl

theorem prologueWidth_eq (l : Locations) (a b c d T : ℕ) :
    prologueWidth l a b c d T =
      a.size + b.size + c.size + d.size + T.size + l.x.size + l.y.size + l.z.size := by
  simp only [prologueWidth,indexWidth_eq,bitCount_eq]
  rfl

theorem epilogueWidth_eq (a b c f : ℕ) :
    epilogueWidth a b c f = a.size + b.size + c.size + f.size := by
  rw [epilogueWidth,indexWidth_eq,bitCount_eq]
  rfl

variable {B a b c d T f i : ℕ} {l : Locations}

theorem Positive.count_size (h : Positive a b c T) :
    (count a b c T).size ≤ indexWidth a b c := by
  rw [indexWidth_eq]
  exact (Nat.size_le_size h.count_le).trans ((product_size _ _).trans
    (Nat.add_le_add_right (product_size _ _) _))

theorem Positive.slab_size (h : Positive a b c T) :
    (slab b c T).size ≤ b.size + c.size := by
  exact (product_size _ _).trans (Nat.add_le_add (Chunks.count_bits h.hb h.ht)
    (Chunks.count_bits h.hc h.ht))

theorem wide {x : ℕ} (hx : x.size ≤ B) : addressBits x ≤ ((window B).env 0).width := by
  rw [operand_width]
  exact hx.trans (Nat.le_add_right ..)

theorem one_width (B : ℕ) : bits (1 : ℤ) ≤ ((window B).env 0).width := by
  rw [operand_width]
  exact (show bits (1 : ℤ) ≤ 11 by decide).trans (Nat.le_add_left ..)

theorem zero_width (B : ℕ) : bits (0 : ℤ) ≤ ((window B).env 0).width :=
  Nat.zero_le _

/-- Input and output widths for the three ceiling operations and two products. -/
structure CountWidths (a b c T B : ℕ) : Prop where
  x : addressBits (blocks a T) ≤ ((window B).env 0).width
  y : addressBits (blocks b T) ≤ ((window B).env 0).width
  z : addressBits (blocks c T) ≤ ((window B).env 0).width
  inner : addressBits (slab b c T) ≤ ((window B).env 0).width
  total : addressBits (count a b c T) ≤ ((window B).env 0).width

theorem countWidths (h : Positive a b c T) (bound : indexWidth a b c ≤ B) :
    CountWidths a b c T B := by
  have total := h.count_size.trans bound
  rw [indexWidth_eq] at bound
  exact ⟨(Chunks.count_bits h.ha h.ht).trans (wide (x := a) (by omega)),
    (Chunks.count_bits h.hb h.ht).trans (wide (x := b) (by omega)),
    (Chunks.count_bits h.hc h.ht).trans (wide (x := c) (by omega)),
    wide (h.slab_size.trans (by omega)), wide total⟩

structure InputWidths (l : Locations) (a b c d T B : ℕ) : Prop where
  aBits : addressBits a ≤ ((window B).env 0).width
  bBits : addressBits b ≤ ((window B).env 0).width
  cBits : addressBits c ≤ ((window B).env 0).width
  dBits : addressBits d ≤ ((window B).env 0).width
  tBits : addressBits T ≤ ((window B).env 0).width
  xBits : addressBits l.x ≤ ((window B).env 0).width
  yBits : addressBits l.y ≤ ((window B).env 0).width
  zBits : addressBits l.z ≤ ((window B).env 0).width

theorem inputWidths (bound : prologueWidth l a b c d T ≤ B) :
    InputWidths l a b c d T B := by
  rw [prologueWidth_eq] at bound
  constructor <;> apply wide <;> omega

theorem counter_width (h : Positive a b c T) (hi : i ≤ count a b c T)
    (bound : indexWidth a b c ≤ B) :
    addressBits i ≤ ((window B).env 0).width ∧
    addressBits (count a b c T - i) ≤ ((window B).env 0).width :=
  ⟨wide ((Nat.size_le_size hi).trans (h.count_size.trans bound)),
    wide ((Nat.size_le_size (Nat.sub_le _ _)).trans (h.count_size.trans bound))⟩

/-- All three outputs and the intermediate remainder fit the index budget. -/
theorem digit_widths (h : Positive a b c T) (hi : i < count a b c T)
    (bound : indexWidth a b c ≤ B) :
    let r := i % slab b c T
    let w := ((window B).env 0).width
    addressBits r ≤ w ∧ addressBits (i / slab b c T) ≤ w ∧
      addressBits (r / blocks c T) ≤ w ∧ addressBits (r % blocks c T) ≤ w := by
  have e := h.inRange hi
  have w := countWidths h bound
  exact ⟨(Nat.size_le_size (Nat.mod_lt i h.slab_pos).le).trans w.inner,
    (Nat.size_le_size e.first.le).trans w.x, (Nat.size_le_size e.second.le).trans w.y,
    (Nat.size_le_size e.third.le).trans w.z⟩

#print axioms indexWidth
#print axioms prologueWidth
#print axioms epilogueWidth
#print axioms Positive.count_size
#print axioms digit_widths

end CVPRelease.ScheduleRAM
