import ExactCVP.ReleaseTreeTailRateGrowth

/-!
# Uniform tail prices over keys and counters

The two interfaces to the leaf estimate are the radius and result width of
the actual job. The separate time allowance is for the actual head at its
entry PC. Neither maximum introduces a factor for the size of its index set.
-/

namespace CVPRelease.TreeTailRate

open ForestLoop (Batch Ready cursor)
open FreshForest (Ports args job edge reserve prepareTime tailPrice amount bound)
open EndLeaf (Request)
open CVP.BinaryFiber (Maps)

variable {D c b H L pc f used left : ℕ} {mode : Bool} {t : Batch}
    {q : Request t.d t.r D c} {p : Ports} {a : TreeHead.Args}

/-- The remaining caller words once the leaf bounds are supplied. -/
structure Counters (a : TreeHead.Args) (b : ℕ) : Prop where
  depth : a.j ≤ b
  quota : a.cap.size ≤ b
  used : a.used.size ≤ b
  concat : a.concat.size ≤ b
  remaining : a.remaining.size ≤ b

def LeafBounds (mode : Bool) (t : Batch) (q : Request t.d t.r D c) (a : TreeHead.Args)
    (pc L : ℕ) : Prop :=
  ∀ M : Maps (15*t.d) t.r, let J := job mode t a q pc M
    J.R ≤ L ∧ J.W.width ≤ L

/-- The joint assumption on one head. Time and leaf estimates may come
from different polynomials and may use different constants. -/
structure HeadAt (mode : Bool) (t : Batch) (q : Request t.d t.r D c) (a : TreeHead.Args)
    (pc H L : ℕ) : Prop where
  time : prepareTime (t := t) mode a q pc ≤ H
  leaf : LeafBounds mode t q a pc L

/-- Only inclusive upper limits occur here. These are the indices of
`FreshForest.bound`, including the zero and terminal indices. -/
def UniformHead (mode : Bool) (t : Batch) (q : Request t.d t.r D c) (p : Ports)
    (pc H L : ℕ) : Prop :=
  ∀ f ≤ t.last (reserve t q), ∀ used ≤ t.slots, ∀ left ≤ t.count,
    HeadAt mode t q (args t p f used left) pc H L

theorem LeafBounds.mono (h : LeafBounds mode t q a pc L) (le : L ≤ b) :
    LeafBounds mode t q a pc b :=
  fun M => ⟨(h M).1.trans le, (h M).2.trans le⟩

/-- Even a zero cursor gives a matrix pointer below the computed destination. -/
theorem job_inputs (h : Counters a b) (leaf : LeafBounds mode t q a pc b)
    (M : Maps (15*t.d) t.r) :
    TailInputs (job mode t a q pc M) (edge t a) b := by
  obtain ⟨rad,word⟩ := leaf M
  have mat := (Nat.size_le_size (job_order mode t a q pc M).1).trans (leaf_scalars rad).2.2.1
  exact ⟨rad,word,h.depth,mat,h.quota,h.used,h.concat,h.remaining⟩

theorem tailPrice_le (h : Counters a b) (leaf : LeafBounds mode t q a pc b) :
    tailPrice mode t q a pc ≤ (a.k+a.cap+1)*poly b := by
  apply Finset.sup_le
  intro M _
  exact budget_le (job_inputs h leaf M)

/-- There is room for two count widths in the number of used slots. -/
theorem counters_of_box (h : BatchInputs t q b) (box : InBox t q f used left)
    (p : Ports) (L : ℕ) : Counters (args t p f used left) (2*b+L) := by
  obtain ⟨_,hu,hl⟩ := cursor_bits h box
  have grow : b ≤ 2*b+L := by omega
  exact ⟨h.depth.trans grow,h.quota.trans grow,hu.trans (Nat.le_add_right ..),
    h.base.trans grow,hl.trans grow⟩

theorem tailPrice_le_of_box (h : BatchInputs t q b) (box : InBox t q f used left)
    (leaf : LeafBounds mode t q (args t p f used left) pc L) :
    tailPrice mode t q (args t p f used left) pc ≤ (t.k+t.cap+1)*poly (2*b+L) :=
  tailPrice_le (counters_of_box h box p L) (leaf.mono (Nat.le_add_left ..))

theorem amount_le (h : BatchInputs t q b) (box : InBox t q f used left)
    (head : HeadAt mode t q (args t p f used left) pc H L) :
    amount mode t q p pc f used left ≤ H + (t.k+t.cap+1)*poly (2*b+L) :=
  Nat.add_le_add head.time (tailPrice_le_of_box h box head.leaf)

/-- The repeated supremum is exactly a universal quantifier over the box. -/
theorem bound_le_iff {u : ℕ} :
    bound mode t q p pc ≤ u ↔ ∀ f used left, InBox t q f used left →
      amount mode t q p pc f used left ≤ u := by
  simp only [bound, Finset.sup_le_iff, Finset.mem_range, Nat.lt_succ_iff, InBox]
  constructor
  · rintro h i j k ⟨hi,hj,hk⟩
    exact h i hi j hj k hk
  · intro h i hi j hj k hk
    exact h i j k ⟨hi,hj,hk⟩

theorem bound_le (h : BatchInputs t q b) (head : UniformHead mode t q p pc H L) :
    bound mode t q p pc ≤ H + (t.k+t.cap+1)*poly (2*b+L) := by
  apply bound_le_iff.mpr
  intro i j k box
  exact amount_le h box (head i box.1 j box.2.1 k box.2.2)

/-- A common scalar bound for all the inputs, head time and both leaf estimates. -/
theorem bound_le_common (h : BatchInputs t q b) (head : UniformHead mode t q p pc b b) :
    bound mode t q p pc ≤ (t.k+t.cap+1)*(b + poly (3*b)) := by
  rw [Nat.mul_add, show 3*b = 2*b+b by omega]
  exact (bound_le h head).trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _)

/-- A genuine visit satisfies all three inequalities, so the same bound
applies to any chosen key at that visit and to the full visit amount. -/
theorem visited {old : LinftySVP.Algorithm.Memory} {xs : List t.Row}
    {s : LinftySVP.Algorithm.State} (h : BatchInputs t q b)
    (head : UniformHead mode t q p pc H L) (v : Ready t old (reserve t q) left xs s) :
    let a := args t p (cursor s) xs.length left
    cursor s ≤ t.base + advance t.count t.k t.cap b ∧
    (∀ M, TreeAppend.width (job mode t a q pc M) (edge t a) ≤ R (2*b+L)) ∧
    tailPrice mode t q a pc ≤ (t.k+t.cap+1)*poly (2*b+L) ∧
    amount mode t q p pc (cursor s) xs.length left ≤ H + (t.k+t.cap+1)*poly (2*b+L) := by
  intro a
  have used := Nat.le_of_add_right_le v.room
  have box : InBox t q (cursor s) xs.length left := ⟨v.upper,used,v.count⟩
  have one := head _ v.upper _ used _ v.count
  exact ⟨v.upper.trans (last_le h.toShape),
    fun M => width_le (job_inputs (counters_of_box h box p L)
      (one.leaf.mono (Nat.le_add_left ..)) M),
    tailPrice_le_of_box h box one.leaf,
    (FreshForest.price_le v p mode pc).trans (bound_le h head)⟩

#print axioms job_inputs
#print axioms tailPrice_le
#print axioms bound_le_iff
#print axioms bound_le
#print axioms bound_le_common
#print axioms visited

end CVPRelease.TreeTailRate
