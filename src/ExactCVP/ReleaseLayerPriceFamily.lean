import ExactCVP.ReleaseLayerPriceProjection

/-! # Uniform prices from separate rates of the input fields -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (bits State)
open GramRebase (Represents)
open CVP.Parameters (Cost HasRate)
open LinkRate (addressBits_rate)
open Spec (Basis)

namespace Instance
variable (a : Instance)

/-- Sufficient layout and mathematical facts for computing all widths.
There are no conditions on cache, chart or result magnitudes. -/
structure Legal : Prop where
  partition : 15*a.x.d ≤ a.x.l
  cols : a.g ≤ a.x.f
  child : a.ch ≤ a.x.f
  represented : ∃ (A : Basis a.m (15*a.x.d+a.x.tail)) (t : Fin a.m → ℚ),
    Represents a.X a.y a.D A t ∧ LinearIndependent ℚ A.col

theorem legal_of_entry {s : State} {A : Basis a.m (15*a.x.d+a.x.tail)} {t : Fin a.m → ℚ}
    (entry : Resident a.x a.X a.y a.D a.g a.ch a.k a.xs a.p s)
    (rep : Represents a.X a.y a.D A t) (full : LinearIndependent ℚ A.col) : a.Legal :=
  ⟨entry.valid.2,(Nat.le_add_right ..).trans entry.layout.colsEnd,
    (Nat.le_add_right ..).trans entry.layout.childEnd, A,t,rep,full⟩

/-- A choice of scalar computed only from the original operands. In
particular, the two table meters are maxima of bit lengths. -/
def width :=
  a.m + a.x.n + a.x.l + a.x.a + a.x.i + a.x.b + a.x.f.size + a.pc.size +
    bits a.p.num + bits a.p.den + bits a.D + ScaledWeights.basisBits a.X a.y +
    WeightJoin.tableBits a.xs.get + a.xs.length.size

def next := (LayerTables.plan a.x a.p a.G a.xs.length a.m a.k a.ctx).next

theorem estimate (ok : a.Legal) : a.Fits (expanded a.width) := by
  have part := ok.partition
  have dim : 15*a.x.d+a.x.tail = a.x.l := Nat.add_sub_of_le part
  have cut := a.ctx.cut
  have data : DataFits a.X a.y a.D a.width := by
    refine ⟨?_,?_,(ScaledWeights.basis_small ..).widen ?_,?_⟩ <;> unfold width <;> omega
  have le := le_expanded a.width
  have rank : a.x.l ≤ expanded a.width := dim.ge.trans (data.rank.trans le)
  have shape : Shape a.x a.m a.k (expanded a.width) := by
    refine ⟨data.ambient.trans le,?_,rank,?_,?_,?_,?_,cut.trans (data.rank.trans le),?_,part⟩
    all_goals unfold width at le ⊢; omega
  have front := shape.frontier
  obtain ⟨A,t,rep,full⟩ := ok.represented
  have child : WeightJoin.tableBits a.xs.get ≤ a.width := by unfold width; omega
  have base : a.G ≤ a.x.f := (Nat.le_add_right ..).trans a.ctx.room
  refine ⟨shape,data.columns.widen le,data.denominator.trans le,?_,?_,
    WeightJoin.table_bound _ (child.trans le),?_,data.cache_small rep full,
    (Nat.size_le_size ok.cols).trans front,(Nat.size_le_size ok.child).trans front,
    (Nat.size_le_size base).trans front,?_⟩
  all_goals apply le_trans _ le; unfold width; omega

end Instance

/-- The frontier and PC can come from any enclosing computation. Their
bit-length rates suffice. The child count itself may have nonzero rate. -/
structure Rates (A : ℕ → ℕ → Instance) (ρ : ℝ) : Prop where
  ambient : HasRate (fun n L => (A n L).m) 0
  original : HasRate (fun n L => (A n L).x.n) 0
  rank : HasRate (fun n L => (A n L).x.l) 0
  exponent : HasRate (fun n L => (A n L).x.a) 0
  index : HasRate (fun n L => (A n L).x.i) 0
  confidence : HasRate (fun n L => (A n L).x.b) 0
  frontier : HasRate (fun n L => (A n L).x.f.size) 0
  position : HasRate (fun n L => (A n L).pc.size) 0
  numerator : HasRate (fun n L => bits (A n L).p.num) 0
  divisor : HasRate (fun n L => bits (A n L).p.den) 0
  denominator : HasRate (fun n L => bits (A n L).D) 0
  columns : HasRate (fun n L => ScaledWeights.basisBits (A n L).X (A n L).y) 0
  coefficients : HasRate (fun n L => WeightJoin.tableBits (A n L).xs.get) 0
  count : HasRate (fun n L => (A n L).xs.length) ρ

variable {A : ℕ → ℕ → Instance} {ρ : ℝ}

theorem Rates.width (r : Rates A ρ) : HasRate (fun n L => (A n L).width) 0 := by
  have dims := ((((r.ambient.add r.original).add r.rank).add r.exponent).add r.index).add r.confidence
  have loc := (dims.add r.frontier).add r.position
  have scalar := ((loc.add r.numerator).add r.divisor).add r.denominator
  exact ((scalar.add r.columns).add r.coefficients).add (addressBits_rate r.count)

/-- One pair of rate-zero factors works jointly for the time, space and
next pointer. Every multiplicity below is the actual child count plus one. -/
theorem uniform (r : Rates A ρ) (ok : ∀ n L, (A n L).Legal) :
    ∃ time space : Cost, HasRate time 0 ∧ HasRate space 0 ∧
      HasRate (fun n L => (A n L).next.size) 0 ∧
      ∀ n L, let a := A n L
        a.fee ≤ (a.xs.length+1)*time n L ∧
        a.next ≤ a.x.f + (a.xs.length+1)*space n L := by
  have w := expanded_rate r.width
  refine ⟨_,_,R_rate w,S_rate w,(cursor_rate w).mono ?_,?_⟩
  · intro n L
    have b := (A n L).estimate (ok n L)
    exact (cursor_le (A n L).ctx b.shape b.count).2
  · intro n L a
    have b := a.estimate (ok n L)
    exact ⟨prefix_le a.ctx b,(capacity a.ctx b.shape).2.2.2⟩

theorem fieldwise_rate (r : Rates A ρ) (ok : ∀ n L, (A n L).Legal) (hr : 0 ≤ ρ) :
    HasRate (fun n L => (A n L).fee) ρ ∧ HasRate (fun n L => (A n L).growth) ρ :=
  family_rate A (expanded_rate r.width) (fun n L => (A n L).estimate (ok n L)) hr r.count

#print axioms Instance.estimate
#print axioms Rates.width
#print axioms uniform
#print axioms fieldwise_rate
end CVPRelease.LayerPrice
