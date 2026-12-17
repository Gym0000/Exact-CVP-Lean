import ExactCVP.ReleaseReaderPriceReaders

/-!
# Both sorts of reader on one shared history

The first table supplies the original forest. At the next forward
index the table is the child of the first auxiliary forest, and so on.
Every observation below is a projection of the same joint experiment.
-/

namespace CVPRelease.ReaderPrice

open Spine (Frame)
open SpineLaw (Table Rows History confidence top read erase reindex rank joint finalTable terminal)
open SpineBudget (Original)
open Spec (Basis)
open RecPlan (fair)
open ForestArgs (emitArgs)
open FreshForest (reader)

variable {p n i d m a L : ℕ} {A : Basis p n} {t : Fin p → ℚ} {Q margin : ℚ}
    {fs back : List (Frame n)} {g : Frame n} {h : History}

/-- The law of the physical auxiliary child after the exact prefix of
backward reads. In particular each supported physical child comes from
a supported live table. -/
theorem auxiliary_law (cert : Original A t Q margin d a L fs.reverse)
    (frame : fs[i]? = some g) (addr : ℕ) :
    let j := auxJob A t g addr
    (finalTable fair A t (confidence n) (fs.drop i).reverse).map (auxRows A g) =
      RecPlan.build fair n (confidence n) j.basis j.target j.Q := by
  intro j
  let x := emitArgs n g.cols g.result.index addr
  let B := Projector.image A g.start
  let e := EmitCast.rank g.cols
  have cast := transport_law x e B j.target g.variance
  have law := congrArg (PMF.map (castRows x e B g.variance)) (prefix_typed cert frame)
  erw [PMF.map_comp] at law
  exact law.trans cast

theorem auxiliary_physical (cert : Original A t Q margin d a L fs.reverse)
    (frame : fs[i]? = some g) (addr : ℕ) :
    let j := auxJob A t g addr
    ∀ C ∈ (RecPlan.build fair n (confidence n) j.basis j.target j.Q).support, Priced L j C := by
  intro j C mem
  have live : C ∈ ((finalTable fair A t (confidence n) (fs.drop i).reverse).map
      (auxRows A g)).support := (congrArg PMF.support (auxiliary_law cert frame addr)).symm ▸ mem
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp live
  exact auxiliary_raw (signed_prefix cert ⟨frame,hz⟩) addr

/-- The full joint law projects to the canonical split child with the
same multiplicities and probabilities as the typed recursive builder. -/
theorem original_law (cert : Original A t Q margin d a L back)
    (e : 15*d+(n-15*d) = n) (addr : ℕ) :
    let j := rootJob A t Q a addr e
    (joint fair A t (confidence n) back).map (fun old => rootRows A Q e (read (rank A Q) (top old))) =
      RecPlan.build fair n (confidence n) j.basis j.target j.Q := by
  intro j
  have law := cert.law.typed
  rw [← SpineLaw.top_joint,PMF.map_comp] at law
  have mapped := congrArg (PMF.map (rootRows A Q e)) law
  rw [PMF.map_comp] at mapped
  exact mapped.trans (transport_law (SpineBudget.original A Q d a addr) e A t Q)

/-- Equality with the original mark reservation recorded in the spine
ledger. This identity holds before the nonempty branch is selected. -/
theorem root_count (e : 15*d+m = n) (A : Basis p n) (t : Fin p → ℚ) (Q : ℚ) (z : Table) :
    let B : Basis p (15*d+m) := fun i j => A i (Fin.cast e j)
    let w := Projector.step B Q n
    let C := reindex (residual e A Q n) (read (rank A Q) z)
    (SeriesRows.prepare B (Nat.le_of_lt_succ w.cut.isLt) t Q n w.index
      (Forest.depth B Q n + 1) C).count = SpineBudget.rootMark e A t Q z := by
  subst n
  have eq := congrFun (SpineLaw.reindex_self (l := rank A Q)) (read (rank A Q) z)
  dsimp only
  erw [eq]
  rfl

/-- Simultaneous bounds on one history, with a distinct address allowed
at every occurrence. There is one additional table for the terminal
singleton, whose row occupies no coefficient words. -/
structure OnHistory (A : Basis p n) (t : Fin p → ℚ) (Q : ℚ) (d a L : ℕ)
    (fs : List (Frame n)) (h : History) : Prop where
  split : 15*d+(n-15*d) = n
  support : h ∈ (joint fair A t (confidence n) fs.reverse).support
  length : h.length = fs.length
  last : h.getLast? = some terminal
  child : read (rank A Q) (top h) ∈ (RecPlan.build fair n (confidence n) A t Q).support
  stored : erase (rootRows A Q split (read (rank A Q) (top h))) = top h
  root : ∀ addr, Priced L (rootJob A t Q a addr split) (rootRows A Q split (read (rank A Q) (top h)))
  live : ∀ i g, fs[i]? = some g → Interval A t fs i g (top (h.drop i))
  projected : ∀ i g, fs[i]? = some g → ∀ addr,
    Priced L (auxJob A t g addr) (auxRows A g (top (h.drop i)))
  words : ∀ i g, fs[i]? = some g →
    erase (auxRows A g (top (h.drop i))) = top (h.drop i)

/-- No hypothesis on the success of the recursion or even on the
existence of an original root is used to bound the shared readers. -/
theorem history (cert : Original A t Q margin d a L fs.reverse)
    (mem : h ∈ (joint fair A t (confidence n) fs.reverse).support) :
    OnHistory A t Q d a L fs h := by
  obtain ⟨shape,child⟩ := SpineBudget.parent_table cert.law mem
  obtain ⟨len,_,last⟩ := cert.law.shape mem
  have live : ∀ i g, fs[i]? = some g → Interval A t fs i g (top (h.drop i)) :=
    fun _ _ frame => Interval.of_history frame mem
  exact ⟨cert.split,mem,len.trans List.length_reverse,last,child,
    (SpineLaw.erase_reindex _ _).trans shape.roundtrip,
    fun addr => (original cert cert.split child addr).1,live,
    fun k f hf => auxiliary_raw (signed_prefix cert (live k f hf)),
    fun k f hf => (aux_rows (signed_prefix cert (live k f hf))).2.1⟩

/-- Joint outcomes of the complete request include the same history
regardless of which raw original roots survived. -/
theorem request_history (cert : Original A t Q margin d a L fs.reverse)
    {e : 15*d+m = n} {zs : Rows n}
    (mem : (h,zs) ∈ (SpineBudget.request fair e A t Q a fs.reverse).support) :
    OnHistory A t Q d a L fs h :=
  history cert ((SpineBudget.request_iff e).mp mem).1

namespace OnHistory

variable (s : OnHistory A t Q d a L fs h)
include s

/-- The original reader on the child captured at the head of this history. -/
theorem original_reader (addr : ℕ) :
    let x := SpineBudget.original A Q d a addr
    let j := rootJob A t Q a addr s.split
    let C := rootRows A Q s.split (read (rank A Q) (top h))
    C.length = (top h).length ∧
    ∀ ne : 0 < C.length,
      let q := reader x j.basis j.target j.Q C ne
      HeadRate.readerSize q ≤ price n L ∧ q.reader.count ≤ price n L ∧
        q.reader.count = SpineBudget.rootMark s.split A t Q (top h) := by
  intro x j C
  have len : (erase C).length = C.length := List.length_map _
  refine ⟨len.symm.trans (congrArg List.length s.stored),?_⟩
  intro ne q
  have b := (s.root addr).estimate ne
  exact ⟨b.size,b.count,root_count s.split A t Q (top h)⟩

/-- Index i+1 is the record consumed by the auxiliary forest of the
pair (i,i+1). A zero first cut may leave that record at full rank. -/
theorem auxiliary_reader (frame : fs[i+1]? = some g) (addr : ℕ) :
    let z := top (h.drop (i+1))
    let x := emitArgs n g.cols g.result.index addr
    let j := auxJob A t g addr
    let C := auxRows A g z
    z ∈ (finalTable fair A t (confidence n) (fs.drop (i+1)).reverse).support ∧
    C.length = z.length ∧
    ∀ ne : 0 < C.length,
      let q := reader x j.basis j.target j.Q C ne
      HeadRate.readerSize q ≤ price n L ∧ q.reader.count ≤ price n L := by
  intro z x j C
  have len : (erase C).length = C.length := List.length_map _
  exact ⟨(s.live _ _ frame).dist,len.symm.trans (congrArg List.length (s.words _ _ frame)),
    (s.projected _ _ frame addr).both⟩

end OnHistory

#print axioms auxiliary_law
#print axioms auxiliary_physical
#print axioms original_law
#print axioms root_count
#print axioms history
#print axioms request_history
#print axioms OnHistory.original_reader
#print axioms OnHistory.auxiliary_reader

end CVPRelease.ReaderPrice
