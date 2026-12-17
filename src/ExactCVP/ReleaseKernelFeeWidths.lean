import ExactCVP.ReleaseKernelFeeGrowth

/-! # Binary widths for the actual relocated code and its operand banks -/

namespace CVPRelease.KernelFee

open CVP.Parameters (Schedule Cost HasRate)
open LinftySVP.Algorithm (Program)
open GroupGate (Data)
open GroupKernel (basics finish growth)
open GroupVisit (saveWidth)
open LinkRate (const_rate scale_rate)

variable {m n w b pc len A : ℕ} {D : Data m n} {Z : Program}

/-- One width for all branches, the live caller save, the winning score,
and the rectangle cursor. The host's length enters the join separately. -/
def width (c : Schedule) (Z : Program) (n b : ℕ) :=
  1024 * (n + b + 3) + ShortBits.width c.h + ShortBits.width (3235 + 16*Z.length)

theorem width_rate (c : Schedule) (Z : Program) {N B : Cost}
    (hn : HasRate N 0) (hb : HasRate B 0) :
    HasRate (fun i j => width c Z (N i j) (B i j)) 0 :=
  ((scale_rate 1024 ((hn.add hb).add (const_rate 3))).add
    (const_rate (ShortBits.width c.h))).add (const_rate (ShortBits.width (3235 + 16*Z.length)))

/-- The register widths used by the successive prices, including the
larger frontier passed to the rectangle after reserving 66 cells. -/
structure Widths (D : Data m n) (Z : Program) (w pc A : ℕ) : Prop where
  rows : m ≤ A
  rank : n ≤ A
  words : w ≤ A
  quota : D.Q.size ≤ A
  label : ∀ j ≤ finish pc Z, j.size ≤ A
  top : (D.p + growth D w).size ≤ A
  early : D.scale + 2 ≤ A
  boot : GroupBoot.width D ≤ A
  load : D.u.size + 2*(w+2) + n + 1 ≤ A
  credit : GroupCredit.width D.c n ≤ A
  save : saveWidth D (basics D w) ≤ A
  cursor : RectEnvelope.cursorBits D.c n m w w (D.p + growth D w + 66).size ≤ A
  winner : GroupWinner.wordBound D.c (D.p + growth D w)
    (GroupVisit.donePC Z (pc+806+2)) (w+2) m n D.v D.Q ≤ A

theorem label_bits (site : pc.size ≤ b) (Z : Program) (j : ℕ) (hj : j ≤ finish pc Z) :
    j.size ≤ b + (3235 + 16*Z.length).size + 1 := by
  apply (Nat.size_le_size hj).trans
  apply (WalkFinish.sum_size ..).trans
  omega

theorem cursor_bits (d : GrowthSizes D w b) (ptr : D.p.size ≤ b) :
    RectEnvelope.cursorBits D.c n m w w (D.p + growth D w + 66).size ≤
      47*n + 48*b + 239 := by
  have high := frontier_bits d ptr (le_refl _)
  have pad : (D.p + growth D w + 66).size ≤ max (D.p + growth D w).size 7 + 1 :=
    WalkFinish.sum_size _ 66
  have q := RectEnvelope.count_size D.c n
  have cap := capacity_bits D w
  have hm := d.rows
  have hw := d.words
  rw [RectEnvelope.cursorBits_eq]
  unfold growthBits at high
  omega

theorem widths (d : Sizes D w pc len b) (Z : Program) :
    Widths D Z w pc (width D.c Z n b) := by
  have hm := d.rows
  have hw := d.words
  have hu := d.left
  have hv := d.right
  have hp := d.pointer
  have hq := quota_bits D
  have high := frontier_bits d.toGrowthSizes hp (le_refl _)
  have site := label_bits d.site Z
  have sm := size_self m
  have sn := size_self n
  unfold growthBits at high
  have early : D.scale ≤ 128*n + 129*b + 768 := by
    unfold Data.scale
    omega
  have boot : GroupBoot.width D ≤ 257*n + 259*b + 1552 + D.c.h.size := by
    unfold GroupBoot.width Data.addrWidth GroupCredit.width
    rw [Nat.size_zero]
    omega
  have last : GroupVisit.donePC Z (pc+806+2) ≤ finish pc Z := by
    unfold GroupVisit.donePC GroupVisit.scorePC finish
    omega
  have winner : (max (D.p + growth D w) (GroupVisit.donePC Z (pc+806+2))).size ≤
      24 * (n + b + 5) + 1 + (3235 + 16*Z.length).size := by
    rw [Incumbent.max_size]
    have := site _ last
    omega
  have cur := cursor_bits d.toGrowthSizes hp
  simp only [width, ShortBits.width_eq]
  constructor
  · omega
  · omega
  · omega
  · omega
  · intro j hj
    have := site j hj
    omega
  · omega
  · omega
  · omega
  · omega
  · unfold GroupCredit.width
    omega
  · simp only [saveWidth, basics, ScoreRAM.scoreWidth, ScoreRAM.dotWidth]
    omega
  · omega
  · unfold GroupWinner.wordBound
    omega

theorem Widths.loaderAddress (h : Widths D Z w pc A) :
    (max (D.p + growth D w) (pc+806+2)).size ≤ A :=
  Incumbent.max_size.mpr ⟨h.top, h.label _ (by unfold finish; omega)⟩

theorem Widths.clearAddress (h : Widths D Z w pc A) :
    (max (D.p + growth D w) (max (max n D.Q) (max m (pc+806+2+828+15)))).size ≤ A := by
  simp only [Incumbent.max_size]
  exact ⟨h.top, ⟨(size_self n).trans h.rank, h.quota⟩,
    (size_self m).trans h.rows, h.label _ (by unfold finish; omega)⟩

theorem Widths.scoreAddress (h : Widths D Z w pc A) :
    (max (D.p + growth D w) (GroupVisit.donePC Z (pc+806+2))).size ≤ A := by
  exact Incumbent.max_size.mpr ⟨h.top, h.label _ (by
    unfold GroupVisit.donePC GroupVisit.scorePC finish
    omega)⟩

#print axioms width
#print axioms width_rate
#print axioms widths
#print axioms Widths.clearAddress

end CVPRelease.KernelFee
