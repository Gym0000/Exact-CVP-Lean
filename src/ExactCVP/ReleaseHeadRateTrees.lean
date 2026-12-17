import ExactCVP.ReleaseHeadRateForest

/-! # Ties to the measured auxiliary trees and to recursive widths -/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args keyed)
open ForestCost (Call Shape TreeCount Slot total)
open ForestLoop (Batch)
open CVP.BinaryFiber (Maps)
open RecursiveWidth (TableBounds)

variable {D d r c n b m j w R W Y : ℕ} {ts : List TreeCount}
    {q : Request d r D c}

/-- This works for each occurrence of a measured tree, including
ones whose inspected prefix is short or whose root list is empty. -/
theorem record_bits (h : Shape m j w R ts) {u : TreeCount} (hu : u ∈ ts) :
    u.records.size = m + 4*w + 1 ∧ u.inspected.size ≤ m + 4*w + 1 ∧
    u.roots.size ≤ m + 4*w + 1 := by
  obtain ⟨e,_,i,z⟩ := h.each u hu
  have len : u.records.size = m + 4*w + 1 := by rw [e,Nat.size_pow]
  exact ⟨len,(Nat.size_le_size i).trans_eq len,(Nat.size_le_size z).trans_eq len⟩

/-- One fixed increment per head plus the exact record storage.
The shape counts all supplied records, including the unread suffix. -/
theorem tree_total (h : Shape m j w R ts) (extra : ℕ) :
    total (fun u => extra + u.records*m) ts =
      R*extra + (R*2^(m+4*w))*m := by
  rw [ForestCost.total_const (c := extra + 2^(m+4*w)*m) (fun u hu => by rw [(h.each u hu).1]),
    h.trees,Nat.mul_add,Nat.mul_assoc R (2^(m+4*w)) m]

theorem slot_total {s : Slot} {H : ℕ} (h : s.Valid n b H) (extra : ℕ) :
    total (fun u => extra + u.records*s.rank) s.trees =
      s.repetitions * extra + ForestCost.rows n b s.rank * s.rank := by
  rw [tree_total h.shape, Slot.repetitions, h.shape.trees]
  rfl

theorem ticket_eq (q : Request d r D c) :
    Nat.clog 2 (LeafPorts.mass q) =
      ForestCost.ticket q.A c q.t q.base.variance q.nOrig q.xs := by
  rw [ForestCost.ticket, dite_eq_left q.pos]
  rfl

/-- The actual auxiliary sequence uses a zero-row shear. Use the
computed cut and index even when the cut is zero. -/
def current (A : Spec.Basis D (15*0+r)) (t : Fin D → ℚ) (Q : ℚ) : Call D :=
  ⟨15*0+r,A,t,Q⟩

section Auxiliary
variable (A : Spec.Basis D (15*0+r)) (t : Fin D → ℚ) (Q : ℚ) (n : ℕ)
    (xs : (current A t Q).Output n) (pos : 0 < xs.length)

def auxiliary : Request 0 r D ((current A t Q).cut n) :=
  TreeHead.reader A ((current A t Q).cut_le n) t Q n ((current A t Q).step n).index
    ((current A t Q).inner n) xs pos

/-- The width, ticket and count for the physical reader coincide
with all three observations of this particular slot. The equalities
do not depend on the tape, the marked result or its retention. -/
theorem auxiliary_slot (b : ℕ) (v : ℚ) (x : Front.Bits ((current A t Q).request n b xs)) :
    let C := current A t Q
    let q := auxiliary A t Q n xs pos
    let s := C.slot n b v xs x
    q.base.leaf.w = s.scalar ∧ Nat.clog 2 (LeafPorts.mass q) = s.ticketBits ∧
    q.reader.count = s.payload ∧
    ∀ u ∈ s.trees, u.records = ForestCost.treeCap n C.rank ∧
      u.records.size = C.rank + 4*Regime.pad n + 1 ∧
      u.digits = u.records*q.J := by
  intro C a s
  have shape : Shape C.rank (C.inner n) (Regime.pad n) (C.reps n b) s.trees :=
    ForestCost.shape (C.inner n) (Regime.pad n) (C.reps n b) (C.reader n xs).sample x
  refine ⟨ForestCost.blank_width A a.hk a.J a.base.variance,?_,?_,?_⟩
  · exact ticket_eq a
  · change a.reader.count = (C.reader n xs).bits
    rw [aux_mark,C.reader_eq]
    rfl
  · intro u hu
    exact ⟨(shape.each u hu).1,(record_bits shape hu).1,(shape.each u hu).2.1⟩

end Auxiliary

/-- The two observed child widths can be read directly from a recursive
table certificate, as given by RecursiveWidth.build_rank_bounds. -/
theorem child_table (h : TableBounds n b Y q.xs) :
    q.xs.length.size ≤ ForestCost.indexCap n b (15*d+r-c) ∧
      EndLeaf.childWidth q.base ≤ Y := by
  have length : q.xs.length ≤ ForestCost.rows n b (15*d+r-c) := h.length
  exact ⟨(ScalarBounds.bits_eq_size _).symm.trans_le (ForestCost.bits_le length),
    child_iff.mpr h.row⟩

/-- The same projection certificate can be carried across successive
cuts. Both job widths use the existing polynomial budgets, including
the suffix width only once per reader output. -/
theorem chain (h : LevelBits.ChainInput q.nOrig W q.A q.t)
    (orig : 0 < q.nOrig) (pos : 0 < q.Q)
    (v : Spine.Fits (RecursiveWidth.varianceCap D q.nOrig W) q.base.variance)
    (level : q.J ≤ q.nOrig)
    (child : TableBounds q.nOrig b (m * RecursiveWidth.increment D q.nOrig W) q.xs)
    (B : LeafPorts.Bases) (k pc : ℕ) (M : Maps (15*d) r) :
    let J := LeafPorts.job (keyed q M) B k pc
    J.H ≤ RecursiveWidth.fieldCap D q.nOrig W ∧
    J.Y ≤ m * RecursiveWidth.increment D q.nOrig W ∧
    J.q.reader.count ≤ RecursiveWidth.markBits D q.nOrig W (8*q.nOrig+b+5) ∧
    ∀ x, ForestBound.Fits ((m+1)*RecursiveWidth.increment D q.nOrig W)
      (J.q.reader.read M x) := by
  intro J
  have hw := LevelBits.inputWidth_le_iff.mpr h.projections.inputs
  have len := RecursiveWidth.length_bits ((Nat.sub_le _ c).trans h.cols) child.length
  have reader := RecursiveWidth.prepare_bounds h orig pos v level q.hk q.xs child.fits
  exact ⟨LevelBits.H_mono le_rfl h.cols hw (CenterBits.fits_iff.mp v) level,
    (child_table child).2,reader.1.trans (RecursiveWidth.markBits_mono len),reader.2 M⟩

#print axioms ticket_eq
#print axioms current
#print axioms auxiliary
#print axioms record_bits
#print axioms tree_total
#print axioms slot_total
#print axioms auxiliary_slot
#print axioms child_table
#print axioms chain

end CVPRelease.HeadRate
