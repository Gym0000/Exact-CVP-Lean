import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseLayerWeight
import ExactCVP.ReleaseLayerTables
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseWeightFrame
import ExactCVP.ReleaseChartPack

/-! # Space and input widths for the weighted chart prefix -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (bits)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (cache)
open PickScan (Fraction)
open Spec (Coeff)
open LayerTables (Context plan)

variable {w m l k N G g ch pc : ℕ} {x : Args} {p : Fraction} {D : ℤ}

/-- The natural scalar parameters are bounded in value. The frontier is
bounded in bits, independently of the number of live words below it. -/
structure Shape (x : Args) (m k w : ℕ) : Prop where
  ambient : m ≤ w
  original : x.n ≤ w
  rank : x.l ≤ w
  split : x.d ≤ w
  exponent : x.a ≤ w
  index : x.i ≤ w
  confidence : x.b ≤ w
  cut : k ≤ w
  frontier : x.f.size ≤ w
  partition : 15*x.d ≤ x.l

theorem Shape.dim (h : Shape x m k w) : 15*x.d+x.tail ≤ w :=
  (Nat.add_sub_of_le h.partition).le.trans h.rank

/-- Bounds on the operands, before executing any part of the 760 instructions.
The seed words can have either sign and a common factor. -/
structure Bounds (x : Args) (X : Data m l) (y : Column m) (D : ℤ)
    (g ch k G : ℕ) (xs : List (Coeff (l-k))) (p : Fraction) (pc w : ℕ) : Prop where
  shape : Shape x m k w
  columns : GramRAM.Small w X y
  denominator : bits D ≤ w
  numerator : bits p.num ≤ w
  divisor : bits p.den ≤ w
  children : Edge.FitsTable w xs.get
  count : xs.length.size ≤ w
  current : ChartPack.Small (cache D X y) w
  colsPtr : g.size ≤ w
  childPtr : ch.size ≤ w
  cachePtr : G.size ≤ w
  position : pc.size ≤ w

theorem row_le {v : Fin m → ℤ} (h : ∀ i, bits (v i) ≤ w) :
    WeightJoin.rowBits v ≤ w := by
  apply Prefix.costBits_le_iff.mpr
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  exact Nat.size_le.mp (h i)

theorem table_le {T : Split.IntTable m l} (h : Edge.FitsTable w T) :
    WeightJoin.tableBits T ≤ w := by
  apply Prefix.costBits_le_iff.mpr
  intro z hz
  obtain ⟨v, hv, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
  exact Nat.size_le.mp (h i j)

theorem basis_le {X : Data m l} {y : Column m} (h : GramRAM.Small w X y) :
    ScaledWeights.basisBits X y ≤ w :=
  max_le (table_le h.1) (row_le h.2)

/-- Exact increment. The weight allocation vanishes for zero children,
whereas the chart still has its cut-dependent size. -/
def increment (m l k N : ℕ) := WeightFrame.allocation m l k N + k*l + 4*k

def fixed (w : ℕ) := 2*(w+1)*w + w*w + 4*w

def reserve (w N : ℕ) := fixed w + N*(w+5)

def S (w : ℕ) := fixed w + (w+5)

theorem next_eq (h : Context x p G N m k) :
    (plan x p G N m k h).next = x.f + increment m (15*x.d+x.tail) k N := by
  rw [ChartPack.Plan.next_eq]
  simp only [plan, WeightFrame.frontier, increment, Nat.add_assoc]

theorem increment_le (hm : m ≤ w) (hl : l ≤ w) (hk : k ≤ w) :
    increment m l k N ≤ reserve w N := by
  have a := (WeightFrame.capacity 0 m l k N).2.1
  simp only [WeightFrame.frontier, Nat.zero_add] at a
  have b : 2*(l+1)*m + N*(l+5) ≤ 2*(w+1)*w + N*(w+5) := by gcongr
  have c := Nat.mul_le_mul hk hl
  unfold increment reserve fixed
  omega

theorem reserve_le (w N : ℕ) : reserve w N ≤ (N+1)*S w := by
  rw [reserve, S, Nat.succ_mul, Nat.mul_add N (fixed w)]
  omega

theorem capacity (h : Context x p G N m k) (b : Shape x m k w) :
    let a := plan x p G N m k h
    x.f ≤ a.F ∧ a.F ≤ a.next ∧ a.next ≤ x.f + reserve w N ∧
      a.next ≤ x.f + (N+1)*S w := by
  intro a
  have hi : a.next ≤ x.f + reserve w N := by
    rw [next_eq]
    exact Nat.add_le_add_left (increment_le b.ambient b.dim b.cut) _
  exact ⟨Nat.le_add_right .., a.front_le, hi, hi.trans (Nat.add_le_add_left (reserve_le ..) _)⟩

/-- Common bit budget for the post-weight and post-chart frontiers. -/
def cursor (w : ℕ) := w + 1 + S w + 1

theorem cursor_le (h : Context x p G N m k) (b : Shape x m k w) (count : N.size ≤ w) :
    let a := plan x p G N m k h
    a.F.size ≤ cursor w ∧ a.next.size ≤ cursor w := by
  intro a
  have succ : (N+1).size ≤ w+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.size_le.mp count
    omega
  have grown := ScalarBounds.size_mul succ (Setup.size_self (S w))
  have old : x.f.size ≤ w+1+S w := b.frontier.trans (by omega)
  have hi := (Nat.size_le_size (capacity h b).2.2.2).trans (ScalarBounds.size_add old grown)
  exact ⟨(Nat.size_le_size a.front_le).trans hi,hi⟩

/-- Every entry PC used for the internal calls fits this bound. -/
def codeBits (w : ℕ) := w + 11

theorem offset_le {j : ℕ} (hp : pc.size ≤ w) (hj : j ≤ 760) :
    (pc+j).size ≤ codeBits w := by
  have hj' := (Nat.size_le_size hj).trans (show (760:ℕ).size ≤ 10 by decide)
  exact ScalarBounds.size_add (hp.trans (Nat.le_add_right w 10)) (hj'.trans (Nat.le_add_left ..))

#print axioms basis_le
#print axioms next_eq
#print axioms capacity
#print axioms cursor_le
end CVPRelease.LayerPrice
