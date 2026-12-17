import ExactCVP.ReleaseReaderPriceGrid

/-!
# Public call sites and physical readback

A supported result of a direct trial, or of either list in a warm
trial, is accompanied by the same supported raw computation. The
bounds also apply at a live cursor without retaining earlier tables.
-/

namespace CVPRelease.ReaderPrice

open Spec (Basis Coeff cvpBits)
open Spine (Frame)
open SpineLaw (Rows confidence joint finalTable backFrame)
open SpineBudget (Original backwards basis)
open RecPlan (fair)
open Greedy (Tapes)
open CVP.Parameters (Schedule cold hot labels table)
open ActualTags (queries tolerance)
open FreshForest (reader)

variable {p n d a L i : ℕ} {A B : Basis p n} {t : Fin p → ℚ} {Q u v margin : ℚ}
    {c : Schedule} {back : List (Frame n)}

/-- The layer handoff may move the output frontier. Neither scalar
observation changes when that address is replaced by the actual one. -/
theorem Priced.reposition {x : ForestArgs.Args} {j : Job p x} {C : j.Children}
    (s : Priced L j C) (ne : 0 < C.length) (addr : ℕ) :
    let q := reader (LayerTables.reposition x addr) j.basis j.target j.Q C ne
    Estimate x.n L q ∧ HeadRate.readerSize q + q.reader.count ≤ price x.n L :=
  ⟨s.estimate ne,s.total ne⟩

/-- Direct access from the physical prefix length. -/
theorem backward (cert : Original A t Q margin d a L back) (hi : i < back.length)
    {z : SpineLaw.Table}
    (mem : z ∈ (finalTable fair A t (confidence n) (back.take (i+1))).support) :
    SignedInterval A t L back[i] z := by
  rw [← SpineLaw.top_joint] at mem
  obtain ⟨old,hold,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  have cur := cert.prefixes i hi old hold
  have hg := SpineBudget.frame_at hi
  exact ⟨frame_bounds cert hg,cert.fields _ hg,cur.table,cur.signed⟩

/-- Read the actual frame at the higher address of a physical pair.
The only additional inputs are the producer's output and the value of
its seed. No layout or cost assumptions on later forests are made. -/
theorem Trial.readback (s : Trial A t Q margin d a L)
    {base row : ℕ} {mem : LinftySVP.Algorithm.Memory}
    {C : LevelReuse.Cache n} {seed : PickScan.Fraction}
    (out : SpineRAM.Output base row (CVPBase.gsLengthSq A) Q C seed mem)
    (val : (seed.num : ℚ) / seed.den = Q) :
    let back := SpineRAM.readBackwards n mem
    Original A t Q margin d a L back ∧
    (∀ h ∈ (joint fair A t (confidence n) back).support,
      OnHistory A t Q d a L (SpineRAM.readPlan n mem) h) ∧
    ∀ i, i+1 < (mem 218).toNat →
      let g := backFrame n mem i
      ∀ z ∈ (finalTable fair A t (confidence n) (back.take (i+1))).support, ∀ addr,
        let j := auxJob A t g addr
        let xs := auxRows A g z
        Priced L j xs ∧ ∀ ne : 0 < xs.length,
          let q := reader (ForestArgs.emitArgs n g.cols g.result.index addr)
            j.basis j.target j.Q xs ne
          HeadRate.readerSize q + q.reader.count ≤ price n L := by
  intro back
  have law := SpineLaw.output out s.source.positive val t (confidence n)
  have cert := s.source.transport law
  refine ⟨cert,?_,?_⟩
  · obtain ⟨forward,rev⟩ := SpineLaw.readback out s.source.positive val
    unfold back
    rw [forward,rev,← SpineBudget.backwards_eq,← show Projector.squares A = CVPBase.gsLengthSq A
      from funext (Projector.squares_eq A)]
    exact s.histories
  · intro k hk g z hz addr j xs
    have lt : k < back.length := by
      rw [show back = SpineRAM.readBackwards n mem from rfl,SpineRAM.readBackwards,
        List.length_ofFn]
      omega
    have here := backward cert lt hz
    have same : back[k] = g := by
      simp only [back,SpineRAM.readBackwards,List.getElem_ofFn,g,backFrame]
    rw [same] at here
    have paid := auxiliary_raw here addr
    exact ⟨paid,paid.total⟩

/-- Record the exact roots used to finish a list. This predicate adds
the reader certificate to an observation of the public program. -/
def Returned (A : Basis p n) (t : Fin p → ℚ) (Q margin : ℚ) (d a L : ℕ)
    (us zs : Rows n) : Prop :=
  ∃ h roots, ∃ s : OnHistory A t Q d a L (frames A Q) h,
    (h,roots) ∈ (SpineBudget.request fair s.split A t Q a (backwards A Q)).support ∧
    ListProgram.finish A t Q margin d a 4 (us,roots) = zs

theorem Trial.returned (s : Trial A t Q margin d a L) (us zs : Rows n) :
    zs ∈ (ListProgram.given A t Q margin fair d a 4 us).support ↔
      Returned A t Q margin d a L us zs := by
  rw [s.given_iff]
  constructor
  · rintro ⟨h,roots,pay,mem,eq⟩
    exact ⟨h,roots,pay,mem,eq⟩
  · rintro ⟨h,roots,pay,mem,eq⟩
    exact ⟨h,roots,pay,mem,eq⟩

/-- The exact cold output, with no restriction on the shared moves. -/
theorem direct_iff (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (hu : u ∈ GridSolve.positions (basis B x) (cold c n)) (us : Rows n) (y : Coeff n) :
    let A := basis B x
    y ∈ (GridSolve.direct A t fair c us u).support ↔
      ∃ zs, Returned A t u RationalChart.Exact.zero (cold c n) (n-labels c n)
        (cvpBits B t).length us zs ∧ CleanList.choose A t zs = y := by
  intro A
  rw [GridSolve.direct,PMF.monad_map_eq_map,PMF.mem_support_map_iff]
  exact exists_congr fun zs => and_congr_left' ((cold_trial full t x hu).returned us zs)

/-- At an arbitrary label both list computations retain the public
wire price. The final search kernel can also fail or return anything. -/
theorem atTag_iff (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (hu : u ∈ GridSolve.positions (basis B x) (cold c n))
    (hv : v ∈ GridSolve.positions (basis B x) (hot c n))
    (us : Rows n) (search : Warm.Search n PMF) (w : Fin n → Bool) (y : Coeff n) :
    let A := basis B x
    let L := (cvpBits B t).length
    let Y := queries A t w
    let done := fun target => Returned A target v (tolerance c n u) (hot c n) (table n) L us
    y ∈ (Warm.atTag A t u v us fair c search w).support ↔
      ∃ left, done Y.1 left ∧ ∃ right, done Y.2 right ∧ y ∈ (search w left right).support := by
  intro A L Y done
  obtain ⟨left,right⟩ := warm_trials full t x (List.mem_filter.mp hu).1 hv w
  change y ∈ ((Warm.make A u v us fair c Y.1).bind fun l =>
    (Warm.make A u v us fair c Y.2).bind (search w l)).support ↔ _
  simp only [PMF.mem_support_bind_iff]
  exact exists_congr fun l => and_congr (left.returned us l)
    (exists_congr fun r => and_congr_left' (right.returned us r))

#print axioms Priced.reposition
#print axioms backward
#print axioms Trial.readback
#print axioms Trial.returned
#print axioms direct_iff
#print axioms atTag_iff

end CVPRelease.ReaderPrice
