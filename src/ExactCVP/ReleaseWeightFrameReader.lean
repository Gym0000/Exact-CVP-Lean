import ExactCVP.ReleaseWeightFramePreserve

/-! # Shared arrays for the exact reader, uniformly in its matrix

The request uses the original variance Q, the actual level index i, and the
given J. Only the quotient at this level is seen by the machine. No chart,
tape, shear, or cumulative words are inputs to this identification.
-/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (projected scale)
open WeightJoin (pairs weights targetBase)
open ScaledWeights (numerator)
open Suffix (lookup total)

variable {d r m k f n i J : ℕ} {X : Data m (15*d+r)} {y : Column m} {D : ℤ}
    {A : Basis m (15*d+r)} {t : Fin m → ℚ} {Q V : ℚ} {q : Request d r m k}
    {xs : List (Coeff (15*d+r-k))} {u v : Memory}

/-- No default row or default map is inserted into the reader. -/
def request (A : Basis m (15*d+r)) (hk : k ≤ 15*d+r) (t : Fin m → ℚ)
    (Q : ℚ) (n i J : ℕ) (xs : List (Coeff (15*d+r-k))) (ne : 0 < xs.length)
    (M : Maps (15*d) r) : Request d r m k :=
  ⟨A,hk,t,Q,n,i,J,xs,ne,M⟩

/-- Decode just the persistent words. Other bases belong to later stages. -/
def bases (u : Memory) (rows qs mat free : ℕ) : LeafPorts.Bases :=
  ⟨(u 151).toNat,(u 152).toNat,rows,qs,mat,free⟩

def raw (X : Data m (15*d+r)) (y : Column m) (q : Request d r m k) (j : Fin q.xs.length) :=
  numerator (projected X y k) (GramCore.run X y k).target (q.xs.get j)

/-- Each numerator is stored a second time beside the unreduced square. -/
def pairRows (X : Data m (15*d+r)) (y : Column m) (D : ℤ) (q : Request d r m k) :
    Split.IntTable q.xs.length 2 :=
  fun j h => if h.val = 0 then raw X y q j else scale X y D k * scale X y D k

/-- A flat word view of all seven arrays built after the Gram workspace. -/
structure Arrays (f : ℕ) (X : Data m (15*d+r)) (y : Column m) (D : ℤ)
    (q : Request d r m k) (u : Memory) : Prop where
  matrix : WordsAt u (base f m (15*d+r)) (zm (Matrix.of (projected X y k)))
  target : WordsAt u (targetBase (base f m (15*d+r)) m (15*d+r-k))
    (vw (GramCore.run X y k).target)
  children : WordsAt u (u 152).toNat (q.xs.flatMap vw)
  scores : WordsAt u (next f m (15*d+r) k q.xs.length) (vw (raw X y q))
  fractions : WordsAt u (u 220).toNat (zm (Matrix.of (pairRows X y D q)))
  weights : WordsAt u (u 222).toNat (vw fun j => (lookup q.base.leaf.tab j : ℤ))
  cumulative : WordsAt u (u 151).toNat (LeafPorts.cumulative q)

/-- The volatile builder descriptor and the persistent register image agree.
All four unused indices in the picker bases are unrestricted. -/
structure Reader (f : ℕ) (X : Data m (15*d+r)) (y : Column m) (D : ℤ)
    (q : Request d r m k) (u : Memory) : Prop where
  ports : Ports f m (15*d+r) k q.xs.length q.nOrig u
  output : ScaledWeights.RequestOutput (base f m (15*d+r)) X y D q u
  count : u 221 = u 150
  sums : u 223 = u 151
  table : u 224 = u 152
  arrays : Arrays f X y D q u
  handoff : ∀ rows qs mat free, ScaledWeights.Handoff q
    (LeafPorts.bases q (bases u rows qs mat free)) u

theorem Result.reader (h : Result f X y D k q.xs V q.nOrig u)
    (rep : GramRebase.Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (hq : 0 < q.Q) (level : V = Pick.qSq q.Q q.nOrig q.i) :
    Reader f X y D q u := by
  subst V
  have p := h.ports
  have out : ScaledWeights.RequestOutput (base f m (15*d+r)) X y D q u :=
    (h.built q.pos).series (ScaledWeights.at_cut rep full q.hk) (q.base.variance_pos hq)
  have first := p.cumulative
  have second := p.table
  rw [sumBase, ite_eq_right q.pos.ne'] at first
  rw [records, ite_eq_right q.pos.ne'] at second
  have matchPtr (rows qs mat free : ℕ) :
      ScaledWeights.Matching (base f m (15*d+r)) q (LeafPorts.bases q (bases u rows qs mat free)) := by
    constructor <;> simp only [LeafPorts.bases, bases, first, second, Int.toNat_natCast, next]
  have ready := fun rows qs mat free => (ScaledWeights.handoff out
    (matchPtr rows qs mat free)).2.2
  have shared := ready 0 0 0 0
  have b := out.physical
  obtain ⟨ps,cnt,wt,cs,rs,_⟩ := b.pointers
  refine ⟨p,out,cnt.trans p.count.symm,cs.trans first.symm,rs.trans second.symm,
    ⟨Edge.tableAt_iff_words.mp b.entry.matrix,CenterRAM.coord_fields.mpr b.entry.target,
      shared.records,?_,?_,?_,?_⟩,ready⟩
  · exact CenterRAM.coord_fields.mpr (fun j => (b.fields j).1)
  · rw [ps,Int.toNat_natCast,← Edge.tableAt_iff_words]
    intro j h
    obtain ⟨_,num,den⟩ := b.fields j
    rw [Nat.mul_comm j.val 2]
    fin_cases h
    · exact num
    · exact den
  · rw [wt,Int.toNat_natCast]
    exact CenterRAM.coord_fields.mpr out.shared.weight
  · exact CenterRAM.coord_fields.mpr ((PickRow.cumulative_iff q.base.leaf.tab).mp shared.cumulative)

theorem Result.every_matrix (h : Result f X y D k xs V n u)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ 15*d+r) (ne : 0 < xs.length) (hq : 0 < Q)
    (level : V = Pick.qSq Q n i) (J : ℕ) (M : Maps (15*d) r) :
    Reader f X y D (request A hk t Q n i J xs ne M) u :=
  Result.reader (q := request A hk t Q n i J xs ne M) h rep full hq level

namespace Reader
variable (h : Reader f X y D q u)
include h

theorem shared (a : PickRow.Bases) (hs : a.sums = (u 151).toNat)
    (ht : a.table = (u 152).toNat) : ScaledWeights.Handoff q a u := by
  have b := h.handoff a.rows a.qs 0 a.src
  constructor
  · rw [hs]; exact b.cumulative
  · rw [ht]; exact b.records

theorem cells (j : Fin q.xs.length) :
    let T := q.base.leaf.tab
    let o := next f m (15*d+r) k q.xs.length
    u (o+j.val) = raw X y q j ∧
    u ((u 220).toNat+2*j.val) = raw X y q j ∧
    u ((u 220).toNat+2*j.val+1) = scale X y D k * scale X y D k ∧
    (u ((u 220).toNat+2*j.val) : ℚ) / (u ((u 220).toNat+2*j.val+1) : ℚ) =
      RationalReader.score q.A q.t q.xs.get j ∧
    u ((u 222).toNat+j.val) = (lookup T j : ℤ) ∧
    u ((u 151).toNat+j.val) = (Weights.cumulative (lookup T) j : ℤ) ∧
    ∀ h : Fin (15*d+r-k), u ((u 152).toNat+j.val*((u 153).toNat-(u 156).toNat)+h.val) =
      q.xs.get j h := by
  intro T o
  have b := h.output.physical
  obtain ⟨rawj,num,den⟩ := b.fields j
  obtain ⟨ps,_,_,_,_,_⟩ := b.pointers
  refine ⟨rawj,?_,?_,h.output.score j,CenterRAM.coord_fields.mp h.arrays.weights j,
    CenterRAM.coord_fields.mp h.arrays.cumulative j,?_⟩
  · rw [ps,Int.toNat_natCast]; exact num
  · rw [ps,Int.toNat_natCast]; exact den
  · rw [h.ports.rank,h.ports.cut,Int.toNat_natCast,Int.toNat_natCast]
    exact CenterRAM.coord_fields.mp ((PickRow.records_iff _ _).mp h.arrays.children j)

theorem mass :
    let T := q.base.leaf.tab
    let b := WeightJoin.precision q.xs.length q.nOrig
    u 25 = (total T : ℤ) ∧ u ((u 113).toNat-1) = u 25 ∧
    2^b ≤ total T ∧ total T ≤ q.xs.length * 2^b ∧
    ∀ ticket < total T, ∃! j, Prefix.TicketCell u (u 151).toNat q.xs.length ticket j := by
  intro T b
  have sh := h.output.shared
  have ne := q.pos
  refine ⟨sh.mass,?_,sh.range.1,sh.range.2,?_⟩
  · rw [h.ports.free,Int.toNat_natCast,frontier_pos ne,limit,Nat.add_sub_assoc ne]
    exact sh.last
  · rw [← h.sums,h.output.physical.built.address,Int.toNat_natCast]
    exact fun _ ht => sh.tickets ht

end Reader

#print axioms request
#print axioms Result.reader
#print axioms Result.every_matrix
#print axioms Reader.shared
#print axioms Reader.cells
#print axioms Reader.mass

end CVPRelease.WeightFrame
