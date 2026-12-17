import ExactCVP.ReleaseHeadRateInput

/-! # Input parameters and exact reader reservations -/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args keyed)
open ScalarBounds (bits ratBits signedBits)
open CVP.BinaryFiber (Maps)

variable {d r D c b pc : ℕ} {a : Args} {q : Request d r D c}

/-- Signed numerator and denominator words, including the target, and
signed suffix entries. A loose sign bit on the maximum covers both
components of a rational even if its denominator is the larger one. -/
def readerSize (q : Request d r D c) :=
  D + (15*d+r) + q.nOrig + q.i + q.J + (LevelBits.inputWidth q.A q.t + 1) +
    (ratBits q.Q + 1) + bits q.xs.length + (EndLeaf.childWidth q.base + 1)

/-- The old pointers to shared arrays will be bounded by the cursor.
All counts except the number of levels enter through binary lengths. -/
def siteSize (a : Args) (pc : ℕ) :=
  a.j + bits a.k + bits a.p + bits a.cap + bits a.used + bits a.concat +
    bits a.remaining + bits pc

def inputSize (a : Args) (q : Request d r D c) (pc : ℕ) :=
  readerSize q + siteSize a pc

structure SiteSize (a : Args) (pc b : ℕ) : Prop where
  inner : a.j ≤ b
  marks : a.k.size ≤ b
  cursor : a.p.size ≤ b
  cap : a.cap.size ≤ b
  used : a.used.size ≤ b
  concat : a.concat.size ≤ b
  left : a.remaining.size ≤ b
  code : pc.size ≤ b

theorem reader_of_le (h : readerSize q ≤ b) : ReaderSize q b := by
  simp only [readerSize, ScalarBounds.bits_eq_size] at h
  constructor <;> omega

theorem site_of_le (h : siteSize a pc ≤ b) : SiteSize a pc b := by
  simp only [siteSize, ScalarBounds.bits_eq_size] at h
  constructor <;> omega

theorem sizes (h : inputSize a q pc ≤ b) : ReaderSize q b ∧ SiteSize a pc b :=
  ⟨reader_of_le ((Nat.le_add_right ..).trans h),site_of_le ((Nat.le_add_left ..).trans h)⟩

theorem readerSize_keyed (q : Request d r D c) (M : Maps (15*d) r) :
    readerSize (keyed q M) = readerSize q := rfl

/-- The caller may instead have individual bounds on signed memory
words. No restriction on the signs of the target or children is needed. -/
theorem of_signed (dim : D ≤ b) (rank : 15*d+r ≤ b)
    (orig : q.nOrig ≤ b) (idx : q.i ≤ b) (lev : q.J ≤ b)
    (mat : ∀ i j, signedBits (q.A i j).num ≤ b ∧ (q.A i j).den.size ≤ b)
    (tgt : ∀ i, signedBits (q.t i).num ≤ b ∧ (q.t i).den.size ≤ b)
    (scale : signedBits q.Q.num ≤ b ∧ q.Q.den.size ≤ b)
    (len : q.xs.length.size ≤ b) (child : ∀ x ∈ q.xs, ∀ j, signedBits (x j) ≤ b) :
    ReaderSize q b := by
  have mag {z : ℤ} (h : signedBits z ≤ b) : z.natAbs.size ≤ b :=
    (Nat.le_succ _).trans ((ScalarBounds.signedBits_eq z).symm.trans_le h)
  have rat {x : ℚ} (h : signedBits x.num ≤ b ∧ x.den.size ≤ b) : ratBits x ≤ b :=
    ScalarBounds.ratBits_le.mpr ⟨mag h.1,h.2⟩
  exact ⟨dim,rank,orig,idx,lev,LevelBits.inputWidth_le_iff.mpr
    ⟨fun i j => CenterBits.fits_iff.mpr (rat (mat i j)),
      fun i => CenterBits.fits_iff.mpr (rat (tgt i))⟩,
    rat scale,len,child_iff.mpr fun i j => mag (child _ (List.get_mem _ i) j)⟩

/-- With an empty shear rectangle on the left this is the blank
scan of ForestCost. The same formula works for a nonempty rectangle
by retaining the actual RationalReader width. -/
theorem mark_eq (q : Request d r D c) :
    q.reader.count = ForestCost.mark q.nOrig c q.xs.length
      (ForestCost.ticket q.A c q.t q.base.variance q.nOrig q.xs)
      (RationalReader.width q.A q.hk q.J q.base.variance) := by
  rw [LeafPorts.count_eq, ForestCost.mark, ite_eq_left q.pos, ForestCost.ticket, dite_eq_left q.pos]
  rfl

theorem aux_mark (q : Request 0 r D c) :
    q.reader.count = ForestCost.mark q.nOrig c q.xs.length
      (ForestCost.ticket q.A c q.t q.base.variance q.nOrig q.xs)
      (RationalChart.widthBits q.A q.hk q.base.variance) := by
  rw [mark_eq, ForestCost.blank_width]

theorem count_le (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q)
    {L H : ℕ} (len : q.xs.length.size ≤ L) (field : EndLeaf.fieldWidth q.base ≤ H) :
    q.reader.count ≤ ForestCost.markCap q.nOrig L c H := by
  have scan : q.base.leaf.w ≤ H :=
    (EndLeaf.reservation (c := q.base) (EndLeaf.chart full pos)).trans field
  rw [mark_eq]
  exact (ForestCost.mark_le (ForestCost.ticket_le _ _ _ (q.base.variance_pos pos) _ _)).trans
    (ForestCost.markCap_mono _ ((ScalarBounds.bits_eq_size _).trans_le len) le_rfl scan)

def tapeBound (b : ℕ) := ForestCost.markCap b b b (fieldBound b)
def strideBound (b : ℕ) := 4 * fieldBound b + 6 * Nat.pow b 3 + b + 91

theorem ReaderSize.cut (s : ReaderSize q b) : c ≤ b := q.hk.trans s.rank

theorem ReaderSize.tape (s : ReaderSize q b) (full : LinearIndependent ℚ q.A.col)
    (pos : 0 < q.Q) : q.reader.count ≤ tapeBound b := by
  refine (count_le full pos s.children s.field).trans ?_
  have := s.orig
  have := s.cut
  simp only [tapeBound,ForestCost.markCap,ScalarBounds.tapeBound_eq,Nat.pow_eq]
  gcongr

theorem ReaderSize.stride (s : ReaderSize q b) (full : LinearIndependent ℚ q.A.col)
    (pos : 0 < q.Q) : (LeafPorts.stride q).size ≤ strideBound b := by
  refine (LeafPorts.stride_bits full pos).trans ?_
  have := s.orig
  have := s.cut
  have := s.field
  simp only [strideBound,Nat.pow_eq]
  gcongr

#print axioms readerSize
#print axioms siteSize
#print axioms inputSize
#print axioms tapeBound
#print axioms strideBound
#print axioms sizes
#print axioms readerSize_keyed
#print axioms of_signed
#print axioms mark_eq
#print axioms aux_mark
#print axioms count_le
#print axioms ReaderSize.tape
#print axioms ReaderSize.stride

end CVPRelease.HeadRate
