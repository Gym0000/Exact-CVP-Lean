import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseTreeTailRate

/-!
# Head estimates at all indices of the forest maximum

The radius uses nine actual address widths. The four old ports need no
ordering relative to the variable cursor. Even a cursor of zero is covered.
-/

namespace CVPRelease.SwitchRate

open EndLeaf (Request)
open ForestLoop (Batch)
open FreshForest (Ports job)
open HeadRate (ReaderSize SiteSize scalar)
open TreeTailRate (Addresses HeadWords BatchInputs PortBits UniformHead pointerCap)
open CVP.BinaryFiber (Maps)
open CVP.Parameters (Cost HasRate)

variable {d r D c b w pc : ℕ} {a : TreeHead.Args} {t : Batch}
    {q : Request t.d t.r D c} {p : Ports}

theorem widen_reader {u : Request d r D c} (h : ReaderSize u b) (le : b ≤ w) :
    ReaderSize u w :=
  ⟨h.ambient.trans le,h.rank.trans le,h.orig.trans le,h.index.trans le,h.level.trans le,
    h.wire.trans le,h.scale.trans le,h.children.trans le,h.words.trans le⟩

theorem widen_ports (h : PortBits p b) (le : b ≤ w) : PortBits p w :=
  ⟨h.sums.trans le,h.table.trans le,h.rows.trans le,h.qs.trans le⟩

theorem site_size (h : HeadWords t q a pc w) : SiteSize a pc w :=
  ⟨h.depth,h.arrivals,h.cursor,h.quota,h.used,h.concat,h.remaining,h.site⟩

/-- A leaf can be priced on its own. No basis validity, chart, physical
layout, or bound on the numerical number of marks occurs here. -/
theorem radius_of_bits (s : ReaderSize q w) (k : a.k.size ≤ w) (mode : Bool)
    (M : Maps (15*t.d) t.r) (addr : Addresses (job mode t a q pc M) w) :
    (job mode t a q pc M).R ≤ HeadRate.radiusBound w := by
  let J := job mode t a q pc M
  have base : EndLeaf.baseBits J.a J.p J.dst (J.pc+28) ≤ 9*w := addr.baseBits
  have marks : J.k.size ≤ w := k
  have rank := s.rank
  have prec : J.q.nOrig^3 ≤ w^3 := Nat.pow_le_pow_left s.orig 3
  have len : J.q.xs.length.size ≤ w := s.children
  have level : J.q.J ≤ w := s.level
  have fields : J.H ≤ HeadRate.fieldBound w := s.field
  have child : J.Y ≤ w := s.words
  have log : J.q.xs.length.size = Nat.log 2 J.q.xs.length + 1 := J.q.base.leaf.log_size
  have port : w ≤ HeadRate.portBound w := by unfold HeadRate.portBound; omega
  change J.R ≤ _
  rw [J.radius_eq,← log]
  simp only [HeadRate.radiusBound,Nat.pow_eq]
  omega

/-- The same field and child bounds work after replacing the request key. -/
theorem leaf_of_bits (s : ReaderSize q w) (k : a.k.size ≤ w) (mode : Bool)
    (M : Maps (15*t.d) t.r) (addr : Addresses (job mode t a q pc M) w) :
    let J := job mode t a q pc M
    J.R ≤ scalar w ∧ J.W.width ≤ scalar w := by
  intro J
  refine ⟨(radius_of_bits (t := t) s k mode M addr).trans ?_,
    (HeadRate.word_le (t := t) s mode a pc M).trans ?_⟩
  all_goals unfold scalar; omega

def headUnit (b : ℕ) := scalar (pointerCap b)

theorem headUnit_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => headUnit (B n L)) 0 :=
  HeadRate.scalar_rate (TreeTailRate.pointerCap_rate h)

/-- The preparation and both selected leaf estimates hold over the full
three-dimensional box, for either installation of the head. -/
theorem uniform_head (h : BatchInputs t q b) (s : ReaderSize q b)
    (ports : PortBits p b) (site : pc.size ≤ b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (mode : Bool) :
    UniformHead mode t q p (pc+87+2) (headUnit b) (headUnit b) := by
  have big := widen_reader s (show b ≤ pointerCap b by unfold pointerCap; omega)
  apply TreeTailRate.uniform_of_estimates h ports site
  · intro a words
    refine (HeadRate.prepare_le (t := t) big (site_size words) full pos mode).trans ?_
    unfold headUnit scalar
    omega
  · intro a words M J addr
    exact leaf_of_bits (t := t) big words.arrivals mode M addr

#print axioms headUnit
#print axioms radius_of_bits
#print axioms leaf_of_bits
#print axioms headUnit_rate
#print axioms uniform_head

end CVPRelease.SwitchRate
