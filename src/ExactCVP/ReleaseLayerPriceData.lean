import ExactCVP.ReleaseLayerPricePlaced

/-! # Removing derived field widths from the caller's obligations -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (Program State bits)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (cache Represents)
open PickScan (Fraction)
open Spec (Basis Coeff cvpBits)
open LayerTables (Context prefixCode)
open LayerScale (Feed)
open CVP.Parameters (Cost HasRate)

variable {m l k g ch G w b pc : ℕ} {x : Args} {p : Fraction} {D : ℤ} {Q : ℚ}

/-- The representation is measured before taking any determinants. -/
structure DataFits (X : Data m l) (y : Column m) (D : ℤ) (w : ℕ) : Prop where
  ambient : m ≤ w
  rank : l ≤ w
  columns : GramRAM.Small w X y
  denominator : bits D ≤ w

/-- After the determinant calculation the same envelope also covers the
integer multiplier used when projecting a new suffix. -/
def expanded (w : ℕ) := GramActual.field w w w

theorem le_expanded (w : ℕ) : w ≤ expanded w := by
  rw [expanded, GramActual.field_eq]
  exact Nat.le_add_right ..

theorem expanded_rate {f : Cost} (h : HasRate f 0) :
    HasRate (fun n L => expanded (f n L)) 0 := field_rate h h h

namespace DataFits
variable {X : Data m l} {y : Column m} {A : Basis m l} {t : Fin m → ℚ}

theorem mono (h : DataFits X y D w) (le : w ≤ b) : DataFits X y D b :=
  ⟨h.ambient.trans le,h.rank.trans le,h.columns.widen le,h.denominator.trans le⟩

theorem store (h : DataFits X y D w) :
    GramInteger.storeBits m l w + w ≤ expanded w := by
  have hm := h.ambient
  have hl := h.rank
  rw [Nat.add_comm, ← GramActual.field_eq, expanded]
  unfold GramActual.field
  gcongr

/-- This bounds the predecessor array as well as the target products and
matrix. Predecessors are actual determinants at earlier cuts. -/
theorem cache_small (h : DataFits X y D w) (rep : Represents X y D A t)
    (full : LinearIndependent ℚ A.col) : ChartPack.Small (cache D X y) (expanded w) := by
  have ind := rep.independent full
  have all := GramInteger.run_bounded (B := w) ind h.columns.1 h.columns.2 l
  have le := (Nat.le_add_right ..).trans h.store
  refine ⟨h.denominator.trans (le_expanded _),?_,
    fun i => (all.pairing i y h.columns.2).trans le,
    fun i j => (all.pairing i (X j) (h.columns.1 j)).trans le⟩
  intro i
  change bits (GramInteger.scale X (GramCore.run X y l) i.val i.isLt.le) ≤ _
  rw [CacheRAM.scale_at_cut]
  exact (GramInteger.run_bounded (B := w) ind h.columns.1 h.columns.2 i.val).denom.trans le

theorem of_wire (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (len : (cvpBits A t).length ≤ w) :
    DataFits (GramScale.columns A t) (GramScale.rhs A t) (Twice.inputDen A t) w := by
  have i := InputBounds.input full t
  exact ⟨i.rows.trans len,i.cols.trans len,(CacheRAM.wire_small A t).widen len,
    (CacheRAM.wire_den A t).2.trans len⟩

end DataFits

/-- Remaining parameters external to the cleared instance. Neither the
cache nor any intermediate or output word is measured. -/
structure Controls (x : Args) (p : Fraction) (xs : List (Coeff l)) (pc w : ℕ) : Prop where
  original : x.n ≤ w
  exponent : x.a ≤ w
  index : x.i ≤ w
  confidence : x.b ≤ w
  frontier : x.f.size ≤ w
  numerator : bits p.num ≤ w
  divisor : bits p.den ≤ w
  children : Edge.FitsTable w xs.get
  count : xs.length.size ≤ w
  position : pc.size ≤ w

theorem Controls.mono {xs : List (Coeff l)} (h : Controls x p xs pc w) (le : w ≤ b) :
    Controls x p xs pc b :=
  ⟨h.original.trans le,h.exponent.trans le,h.index.trans le,h.confidence.trans le,
    h.frontier.trans le,h.numerator.trans le,h.divisor.trans le,
    fun i j => (h.children i j).trans le,h.count.trans le,h.position.trans le⟩

variable {s : State} {P : Program} {X : Data m (15*x.d+x.tail)} {y : Column m}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}

theorem Resident.shape (entry : Resident x X y D g ch k xs p s)
    (c : Controls x p xs s.pc w) (data : DataFits X y D w) : Shape x m k w := by
  have rank := entry.rank.le.trans data.rank
  have part := entry.valid.2
  exact ⟨data.ambient,c.original,rank,by omega,c.exponent,c.index,c.confidence,
    entry.cut.trans data.rank,c.frontier,part⟩

theorem of_resident (h : Context x p G xs.length m k) (entry : Resident x X y D g ch k xs p s)
    (c : Controls x p xs s.pc w) (data : DataFits X y D w)
    (small : ChartPack.Small (cache D X y) w) : Bounds x X y D g ch k G xs p s.pc w := by
  have ptr {i n : ℕ} (lo : i+n ≤ x.f) : i.size ≤ w :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans lo)).trans c.frontier
  exact ⟨entry.shape c data,data.columns,data.denominator,c.numerator,c.divisor,c.children,c.count,small,
    ptr entry.layout.colsEnd,ptr entry.layout.childEnd,ptr h.room,c.position⟩

theorem derive (h : Context x p G xs.length m k) (entry : Resident x X y D g ch k xs p s)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (c : Controls x p xs s.pc w) (data : DataFits X y D w) :
    Bounds x X y D g ch k G xs p s.pc (expanded w) :=
  of_resident h entry (c.mono (le_expanded _)) (data.mono (le_expanded _)) (data.cache_small rep full)

/-- The three base pointers are bounded by layout. The current cache is
bounded by Gram arithmetic. The initial scale is allowed to be unreduced. -/
theorem placed_of_inputs (h : Context x p G xs.length m k) (entry : Feed x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (c : Controls x p xs s.pc w) (data : DataFits X y D w)
    (site : Guest.Placed P s.pc (prefixCode s.pc)) :
    ∃ z j, Placed P s z j (expanded w) x X y D g ch k G xs p Q h :=
  placed h entry addr cells rep full pos eq (derive h (resident entry) rep full c data) site

theorem placed_wire (h : Context x p G xs.length m k)
    (entry : Feed x (GramScale.columns A t) (GramScale.rhs A t) (Twice.inputDen A t) g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (LevelReuse.prepare A t) s.mem)
    (full : LinearIndependent ℚ A.col) (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (c : Controls x p xs s.pc w) (len : (cvpBits A t).length ≤ w)
    (site : Guest.Placed P s.pc (prefixCode s.pc)) :
    ∃ z j, Placed P s z j (expanded w) x (GramScale.columns A t) (GramScale.rhs A t)
      (Twice.inputDen A t) g ch k G xs p Q h :=
  placed_of_inputs h entry addr cells (GramRebase.original A t) full pos eq c
    (DataFits.of_wire full t len) site

#print axioms expanded_rate
#print axioms DataFits.cache_small
#print axioms DataFits.of_wire
#print axioms derive
#print axioms placed_of_inputs
#print axioms placed_wire
end CVPRelease.LayerPrice
