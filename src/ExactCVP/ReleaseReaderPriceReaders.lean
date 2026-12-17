import ExactCVP.ReleaseReaderPriceCast

/-!
# The two concrete forest readers

The auxiliary job uses the later frame of each pair. The original
job takes its split from the filter. Both have the precision of the
original rank and accept arbitrary output addresses.
-/

namespace CVPRelease.ReaderPrice

open Spine (Frame)
open SpineLaw (Table Rows confidence read erase reindex rank)
open SpineBudget (Original localRank Signed coefficients)
open Spec (Basis)
open RecPlan (fair)
open ForestArgs (emitArgs)
open RationalChart (projectOff)
open FreshForest (reader)

variable {p n i d a L : ℕ} {A : Basis p n} {t : Fin p → ℚ} {Q margin : ℚ}
    {fs back : List (Frame n)} {g : Frame n} {z : Table}

/-- The empty shear prefix is retained in the physical column type. -/
def auxJob (A : Basis p n) (t : Fin p → ℚ) (g : Frame n) (addr : ℕ) :
    Job p (emitArgs n g.cols g.result.index addr) :=
  ⟨EmitCast.widen (Projector.image A g.start),projectOff A g.start t,g.variance⟩

/-- Decode the live table at the local recursive rank, then change its
coordinate type to the residual rank on the widened basis. -/
def auxRows (A : Basis p n) (g : Frame n) (z : Table) :=
  EmitCast.childRows (Projector.image A g.start) g.variance n (read (localRank A g) z)

/-- Alternatively the rows can be read at their stored width and cast
directly. Row order, delimiters and the integer payload are unchanged. -/
theorem aux_rows (s : SignedInterval A t L g z) :
    let B := Projector.image A g.start
    let e := (EmitCast.residual B g.variance n).trans s.child.dimension
    let xs := auxRows A g z
    xs = reindex e (read g.remaining z) ∧ erase xs = z ∧ xs.length = z.length ∧
      ForestArgs.rowWords xs = z.flatten := by
  intro B e xs
  have eq : xs = reindex e (read g.remaining z) := by
    unfold xs auxRows EmitCast.childRows
    erw [SpineLaw.read_reindex s.child.dimension,SpineLaw.reindex_trans]
  have words : erase xs = z := by rw [eq,SpineLaw.erase_reindex,s.child.roundtrip]
  exact ⟨eq,words,by rw [eq,reindex,List.length_map,SpineLaw.read,List.length_map],
    (SpineLaw.flatten_erase xs).symm.trans (congrArg List.flatten words)⟩

/-- A local signed interval suffices for pricing, prior to conditioning
on a particular outcome of the forest that will consume the table. -/
theorem auxiliary_raw (s : SignedInterval A t L g z) (addr : ℕ) :
    Priced L (auxJob A t g addr) (auxRows A g z) := by
  let B := Projector.image A g.start
  let y := projectOff A g.start t
  have fields := s.fields
  unfold SpineBudget.FrameFields at fields
  rw [s.frame.result] at fields
  have signed : Signed (coefficients n L) (erase (read (localRank A g) z)) := by
    rw [SpineLaw.read_reindex s.child.dimension,SpineLaw.erase_reindex,s.child.roundtrip]
    exact s.uniform
  exact price_cast (emitArgs n g.cols g.result.index addr) (EmitCast.rank g.cols)
    (B := B) (t := y) (Q := g.variance) (C := read (localRank A g) z)
    (congrArg Next.Result.index s.frame.result) fields s.frame.variance s.child.supported signed

/-- Bound the exact request constructed by the forward-indexed live
table. Its count is also the count used by the erased auxiliary mark. -/
theorem auxiliary (cert : Original A t Q margin d a L fs.reverse)
    (x : Interval A t fs i g z) (addr : ℕ) :
    let j := auxJob A t g addr
    let xs := auxRows A g z
    Priced L j xs ∧ erase xs = z ∧ xs.length = z.length ∧
    ∀ ne : 0 < xs.length,
      let q := reader (emitArgs n g.cols g.result.index addr) j.basis j.target j.Q xs ne
      Estimate n L q ∧ HeadRate.readerSize q ≤ price n L ∧ q.reader.count ≤ price n L ∧
      q.reader.count = (SpineLaw.marks (Projector.image A g.start) (projectOff A g.start t)
        g.variance n g.result z).bits := by
  intro j xs
  have s := signed_prefix cert x
  have pay := auxiliary_raw s addr
  have rows := aux_rows s
  refine ⟨pay,rows.2.1,rows.2.2.1,?_⟩
  intro ne q
  have bound := pay.estimate ne
  refine ⟨bound,bound.size,bound.count,?_⟩
  conv => rhs; rw [s.frame.result]
  exact (EmitCast.count (Projector.image A g.start) (projectOff A g.start t)
    g.variance n (read (localRank A g) z)).symm

/-- The canonical original matrix, with no change of basis beyond the
column cast necessitated by the split. -/
def rootJob (A : Basis p n) (t : Fin p → ℚ) (Q : ℚ) {d : ℕ} (a addr : ℕ)
    (e : 15*d+(n-15*d) = n) : Job p (SpineBudget.original A Q d a addr) :=
  ⟨fun i j => A i (Fin.cast e j),t,Q⟩

def rootRows (A : Basis p n) (Q : ℚ) {d : ℕ} (e : 15*d+(n-15*d) = n)
    (C : Rows (rank A Q)) := reindex (residual e A Q n) C

/-- The original table is a result of the actual typed builder, with no
assumption that its rows solve the intended geometric problem. -/
theorem original (cert : Original A t Q margin d a L back)
    (e : 15*d+(n-15*d) = n) {C : Rows (rank A Q)}
    (mem : C ∈ (RecPlan.build fair n (confidence n) A t Q).support) (addr : ℕ) :
    let j := rootJob A t Q a addr e
    let xs := rootRows A Q e C
    Priced L j xs ∧ erase xs = erase C ∧ xs.length = C.length ∧
    ∀ ne : 0 < xs.length,
      let q := reader (SpineBudget.original A Q d a addr) j.basis j.target j.Q xs ne
      Estimate n L q ∧ HeadRate.readerSize q ≤ price n L ∧ q.reader.count ≤ price n L := by
  intro j xs
  have pay := price_cast (SpineBudget.original A Q d a addr) e
    (B := A) (t := t) (Q := Q) (C := C) rfl
    (SpineBudget.initial_fields cert.dimension cert.input) cert.input.scale.fits mem
    (original_child cert mem).2
  exact ⟨pay,SpineLaw.erase_reindex _ _,List.length_map _,
    fun ne => ⟨pay.estimate ne,pay.both ne⟩⟩

/-- The same conclusion when the child has already been returned at the
physical split rank. It need not be presented along with a preimage. -/
theorem original_physical (cert : Original A t Q margin d a L back)
    (e : 15*d+(n-15*d) = n) (addr : ℕ) :
    let j := rootJob A t Q a addr e
    ∀ C ∈ (RecPlan.build fair n (confidence n) j.basis j.target j.Q).support, Priced L j C := by
  intro j C mem
  have law := transport_law (SpineBudget.original A Q d a addr) e A t Q
  have mapped : C ∈ ((RecPlan.build fair n (confidence n) A t Q).map (rootRows A Q e)).support :=
    (congrArg PMF.support law).symm ▸ mem
  obtain ⟨Y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp mapped
  exact (original cert e hy addr).1

#print axioms auxJob
#print axioms auxRows
#print axioms rootJob
#print axioms rootRows
#print axioms aux_rows
#print axioms auxiliary_raw
#print axioms auxiliary
#print axioms original
#print axioms original_physical

end CVPRelease.ReaderPrice
