import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseAuxWalk
import ExactCVP.ReleaseVacantRate
import ExactCVP.ReleaseSwitchRateHead

/-! # From physical argument widths to the nonempty reader and all head jobs -/

namespace CVPRelease.SwitchRate

open ForestArgs (Args)
open ForestLoop (Batch)
open FreshForest (Ports reader)
open ForestSwitch (Children start)
open TreeTailRate (PortBits inputCap UniformHead)
open CVP.Parameters (Cost HasRate)
open LinkRate (scale_rate const_rate)

variable {m b len pc : ℕ} {x : Args} {A : Spec.Basis m (15*x.d+x.tail)}
    {t : Fin m → ℚ} {Q : ℚ} {xs : Children x A Q} {p : Ports}

/-- The inherited fields are the six numerical parameters, the cursor
width and the actual host and PC widths. The switch index and reader
index can differ in the scalar theorem. -/
structure Inputs (x : Args) (A : Spec.Basis m (15*x.d+x.tail)) (t : Fin m → ℚ)
    (Q : ℚ) (xs : Children x A Q) (p : Ports) (len pc b : ℕ) : Prop
    extends VacantRate.Sizes x len pc b where
  ambient : m ≤ b
  inner : x.j ≤ b
  projection : (Projector.step A Q x.n).index ≤ b
  depth : Forest.depth A Q x.n ≤ b
  ports : PortBits p b
  children : xs.length.size ≤ b
  signed : ∀ v ∈ xs, ∀ i, ScalarBounds.signedBits (v i) ≤ b
  wire : LevelBits.inputWidth A t ≤ b
  rational : ScalarBounds.ratBits Q ≤ b

/-- The vacant arm does not use the rational chart. -/
def ChartOK (A : Spec.Basis m (15*x.d+x.tail)) (Q : ℚ) (xs : Children x A Q) : Prop :=
  0 < xs.length → LinearIndependent ℚ A.col ∧ 0 < Q

/-- The physical rank is bounded by 16 b even before checking the split.
The reader takes the successor of the depth. -/
def readerCap (b : ℕ) := 16*b+1

def rawCap (b : ℕ) := readerCap b + 12 + HeadRate.tapeBound (readerCap b)

def batchCap (b : ℕ) := inputCap (rawCap b)

theorem readerCap_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => readerCap (B n L)) 0 :=
  (scale_rate 16 h).add (const_rate 1)

theorem rawCap_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => rawCap (B n L)) 0 :=
  ((readerCap_rate h).add (const_rate 12)).add (HeadRate.Poly.tape.rate (readerCap_rate h))

theorem batchCap_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => batchCap (B n L)) 0 :=
  TreeTailRate.inputCap_rate (rawCap_rate h)

theorem le_readerCap (b : ℕ) : b ≤ readerCap b := by unfold readerCap; omega

theorem readerCap_le (b : ℕ) : readerCap b ≤ rawCap b :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem rawCap_le (b : ℕ) : rawCap b ≤ batchCap b := TreeTailRate.le_inputCap _

theorem Inputs.reader_size (h : Inputs x A t Q xs p len pc b) (ne : 0 < xs.length) :
    HeadRate.ReaderSize (reader x A t Q xs ne) (readerCap b) := by
  have g := le_readerCap b
  refine ⟨h.ambient.trans g,h.toBounds.rank_le.trans (Nat.le_succ _),h.rank.trans g,
    h.projection.trans g,Nat.succ_le_succ (h.depth.trans (by omega : b ≤ 16*b)),
    h.wire.trans g,h.rational.trans g,h.children.trans g,HeadRate.child_iff.mpr ?_⟩
  intro i j
  have bits := h.signed _ (List.get_mem xs i) j
  rw [ScalarBounds.signedBits_eq] at bits
  exact (Nat.le_of_succ_le bits).trans g

theorem start_bits (site : pc.size ≤ b) : (start pc).size ≤ b+12 :=
  TreeTailRate.offset_bits site (by decide)

theorem Inputs.tail_inputs (h : Inputs x A t Q xs p len pc b) (ne : 0 < xs.length)
    (full : LinearIndependent ℚ A.col) (pos : 0 < Q) :
    TreeTailRate.Inputs x (reader x A t Q xs ne) (start pc) (rawCap b) := by
  have g := (le_readerCap b).trans (readerCap_le b)
  refine ⟨h.rank.trans g,h.current.trans g,h.split.trans g,h.exponent.trans g,
    h.index.trans g,h.confidence.trans g,h.pointer.trans g,(start_bits h.start).trans ?_,
    ((h.reader_size ne).tape full pos).trans (Nat.le_add_left ..)⟩
  exact (Nat.add_le_add_right (le_readerCap b) 12).trans (Nat.le_add_right ..)

/-- Uniformity is a conclusion, including at the zero cursor and the
far endpoints of all three maxima. The test occupies its own PC. -/
theorem Inputs.head (h : Inputs x A t Q xs p len pc b) (ne : 0 < xs.length)
    (full : LinearIndependent ℚ A.col) (pos : 0 < Q) (mode : Bool) :
    UniformHead mode (Batch.fromArgs x) (reader x A t Q xs ne) p (start pc+87+2)
      (headUnit (batchCap b)) (headUnit (batchCap b)) := by
  have z := h.tail_inputs ne full pos
  have big := (readerCap_le b).trans (rawCap_le b)
  exact uniform_head z.batch (widen_reader (h.reader_size ne) big)
    (widen_ports h.ports ((le_readerCap b).trans big)) (z.site.trans (rawCap_le b)) full pos mode

#print axioms readerCap
#print axioms rawCap
#print axioms batchCap
#print axioms Inputs.reader_size
#print axioms Inputs.tail_inputs
#print axioms Inputs.head
#print axioms batchCap_rate

end CVPRelease.SwitchRate
