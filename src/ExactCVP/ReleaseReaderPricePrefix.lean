import ExactCVP.ReleaseReaderPriceScalar

/-!
# Live tables and the joint physical history

Frames are indexed in forward order. At index i the physical traversal
has read precisely the reverse of the suffix starting at i.
-/

namespace CVPRelease.ReaderPrice

open Spine (Frame)
open SpineLaw (Table Rows History joint finalTable confidence top read erase rank)
open SpineBudget (Original Child Signed increment coefficients localRank)
open Spec (Basis)
open RecPlan (fair)

variable {p n i d a L : ℕ} {A : Basis p n} {t : Fin p → ℚ} {Q margin : ℚ}
    {fs back : List (Frame n)} {g : Frame n} {z : Table} {h : History}

/-- The table available at one step, with no requirement on its length. -/
structure Interval (A : Basis p n) (t : Fin p → ℚ) (fs : List (Frame n))
    (i : ℕ) (g : Frame n) (z : Table) : Prop where
  frame : fs[i]? = some g
  dist : z ∈ (finalTable fair A t (confidence n) (fs.drop i).reverse).support

/-- Exact projection of the full experiment to one of its live tables.
The table is observed on the same history, without a new draw. -/
theorem marginal (A : Basis p n) (t : Fin p → ℚ) (hi : i < fs.length) :
    (joint fair A t (confidence n) fs.reverse).map (fun h => top (h.drop i)) =
      finalTable fair A t (confidence n) (fs.drop i).reverse := by
  have law := SpineLaw.joint_drop A t (confidence n) (fs.take i) fs[i] (fs.drop (i+1))
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop, List.length_take,
    Nat.min_eq_left hi.le] at law
  rw [← SpineLaw.top_joint, ← law, PMF.map_comp]
  rfl

theorem Interval.of_history (frame : fs[i]? = some g)
    (mem : h ∈ (joint fair A t (confidence n) fs.reverse).support) :
    Interval A t fs i g (top (h.drop i)) := by
  refine ⟨frame,?_⟩
  rw [← marginal A t (List.getElem?_eq_some_iff.mp frame).choose]
  exact (PMF.mem_support_map_iff ..).mpr ⟨h,mem,rfl⟩

theorem Interval.extend (x : Interval A t fs i g z) :
    ∃ h ∈ (joint fair A t (confidence n) fs.reverse).support, top (h.drop i) = z := by
  have mem := x.dist
  rw [← marginal A t (List.getElem?_eq_some_iff.mp x.frame).choose] at mem
  exact (PMF.mem_support_map_iff ..).mp mem

/-- Both physical position and prefix length, including the last record
and the case where the entire plan consists of a single frame. -/
theorem position (frame : fs[i]? = some g) :
    let k := fs.length - 1 - i
    ∃ hk : k < fs.reverse.length, fs.reverse[k] = g ∧
      fs.reverse.take (k+1) = (fs.drop i).reverse := by
  intro k
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp frame
  have hk : k < fs.reverse.length := by rw [List.length_reverse]; unfold k; omega
  refine ⟨hk,?_,?_⟩
  · rw [List.getElem_reverse]
    congr 1
    unfold k
    omega
  · rw [List.take_reverse, show fs.length - (k+1) = i by unfold k; omega]

/-- Width and arithmetic information obtained at a live interval. The
signed bound is proportional to the remaining rank at this frame. -/
structure SignedInterval (A : Basis p n) (t : Fin p → ℚ) (L : ℕ) (g : Frame n)
    (z : Table) : Prop where
  frame : InputBounds.FrameBounds A t L g
  fields : SpineBudget.FrameFields A t L g
  child : Child A t (confidence n) g z
  signed : Signed (g.remaining * increment n L) z

theorem frame_bounds (cert : Original A t Q margin d a L back) (hg : g ∈ back.reverse) :
    InputBounds.FrameBounds A t L g := by
  rw [cert.law.records,List.reverse_reverse,← show Projector.squares A = CVPBase.gsLengthSq A
    from funext (Projector.squares_eq A)] at hg
  exact cert.input.plan.frames g hg

/-- The prefix contract provides the signed words even when the child
table is empty or the preceding greedy run failed to reduce its basis. -/
theorem signed_prefix (cert : Original A t Q margin d a L fs.reverse) (x : Interval A t fs i g z) :
    SignedInterval A t L g z := by
  obtain ⟨hk,atK,take⟩ := position x.frame
  have mem := x.dist
  rw [← take, ← SpineLaw.top_joint] at mem
  obtain ⟨old,hold,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  have cur := cert.prefixes _ hk old hold
  have child := cur.table
  have signed := cur.signed
  rw [atK] at child signed
  have hg : g ∈ fs.reverse.reverse := List.mem_reverse.mpr (atK ▸ List.getElem_mem hk)
  exact ⟨frame_bounds cert hg,cert.fields g hg,child,signed⟩

/-- Decoding the prefix at the recomputed local cut gives precisely the
original typed recursive distribution, including the empty result. -/
theorem prefix_typed (cert : Original A t Q margin d a L fs.reverse)
    (frame : fs[i]? = some g) :
    (finalTable fair A t (confidence n) (fs.drop i).reverse).map (read (localRank A g)) =
      RecPlan.build fair n (confidence n) (Projector.image A g.start)
        (RationalChart.projectOff A g.start t) g.variance := by
  obtain ⟨hk,atK,take⟩ := position frame
  have law := cert.law.prefix_typed hk
  rw [take,atK] at law
  exact law

theorem SignedInterval.uniform (s : SignedInterval A t L g z) :
    Signed (coefficients n L) z :=
  s.signed.mono (Nat.mul_le_mul_right _ ((Nat.sub_le n g.finish).trans (Nat.le_succ _)))

/-- Recover the signed input of the original forest directly from any
typed result. No separate history witness is required from the caller. -/
theorem original_child (cert : Original A t Q margin d a L back)
    {C : Rows (rank A Q)} (mem : C ∈ (RecPlan.build fair n (confidence n) A t Q).support) :
    SpineBudget.TableSize n (confidence n) (rank A Q) (erase C) ∧
    Signed (coefficients n L) (erase C) := by
  have live : erase C ∈ (finalTable fair A t (confidence n) back).support := by
    rw [cert.law.live]
    exact (PMF.mem_support_map_iff ..).mpr ⟨C,mem,rfl⟩
  rw [← SpineLaw.top_joint] at live
  obtain ⟨hist,hh,eq⟩ := (PMF.mem_support_map_iff ..).mp live
  rw [← eq]
  have words := (SpineBudget.tape_bounds cert.law cert.allowed cert.fields hh).1
  exact ⟨(SpineBudget.parent_table cert.law hh).1,words.mono
    (Nat.mul_le_mul_right _ ((Nat.sub_le n (16*d)).trans (Nat.le_succ _)))⟩

#print axioms marginal
#print axioms Interval.of_history
#print axioms Interval.extend
#print axioms position
#print axioms frame_bounds
#print axioms signed_prefix
#print axioms prefix_typed
#print axioms SignedInterval.uniform
#print axioms original_child

end CVPRelease.ReaderPrice
