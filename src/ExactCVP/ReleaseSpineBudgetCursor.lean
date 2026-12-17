import ExactCVP.ReleaseSpineBudgetController

/-!
# Local payment after a prefix of backward reads

The list of charged calls is a prefix of the full edge list, including
when no record has yet been fetched. A nonempty prefix has a joint
continuation and its current row and bit budgets hold at the cursor.
-/

namespace CVPRelease.SpineBudget

open CVPBase (gsLengthSq)
open Spine (Frame)
open SpineLaw (Agreement edges rank confidence joint History Table top)
open RecPlan (fair)
open ForestCost (total rows indexCap)

variable {p n d L i : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {back : List (Frame n)} {h : History} {g : Frame n}

theorem edges_take (back : List (Frame n)) (k : ℕ) :
    edges (back.take k) = (edges back).take (k-1) := by
  induction k generalizing back with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => cases back <;> rfl
    | succ k =>
      match back with
      | [] => rfl
      | [_] => rfl
      | f :: g :: rest =>
        rw [List.take_succ_cons, List.take_succ_cons, SpineLaw.edges_cons, SpineLaw.edges_cons]
        exact congrArg ((g,f) :: ·) (ih (g :: rest))

theorem prefix_total (back : List (Frame n)) (k : ℕ) (price : Edge n → ℕ) :
    total price (edges (back.take k)) ≤ total price (edges back) := by
  have h := total_append price ((edges back).take (k-1)) ((edges back).drop (k-1))
  rw [List.take_append_drop] at h
  rw [edges_take]
  exact (Nat.le_add_right ..).trans_eq h.symm

theorem prefix_charge (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true) (base : Frame n → ℕ) (k U : ℕ)
    (price : Edge n → ℕ)
    (step : ∀ e ∈ edges (back.take k), price e ≤ volume (emitted base e) * U) :
    total price (edges (back.take k)) ≤ recordLimit n d * 3 * U := by
  refine (ForestCost.total_factor step).trans (Nat.mul_le_mul_right _ ?_)
  exact (prefix_total back k _).trans (counts law ok base).volume

theorem prefix_trace (law : Agreement A t q (confidence n) back) (hi : i < back.length) :
    Spine.Trace (gsLengthSq A) n (back[i] :: (back.take i).reverse) := by
  have tr := law.trace
  rw [SpineLaw.split_at hi] at tr
  exact SpineLaw.trace_tail tr

/-- All controllers and all earlier requests of the live experiment fit
the full budget. The remaining rank at this cursor controls its width. -/
structure Cursor (A : Spec.Basis p n) (t : Fin p → ℚ) (d L : ℕ)
    (back : List (Frame n)) (i : ℕ) (hi : i < back.length) (h : History) : Prop where
  extension : ∃ full ∈ (joint fair A t (confidence n) back).support,
    full.drop (back.length-(i+1)) = h
  length : h.length = i+1
  table : Child A t (confidence n) back[i] (top h)
  rank : back[i].remaining ≤ residual n d
  rows : (top h).length ≤ rowLimit n d
  counter : (top h).length.size ≤ indexCap n (confidence n) (residual n d)
  payload : (top h).flatten.length ≤ rowLimit n d * residual n d
  scans : SpineBudget.scans h ≤ recordLimit n d + 1
  words : SpineBudget.words h ≤ (recordLimit n d + 1) * n
  signed : Signed (back[i].remaining * increment n L) (top h)
  history : ∀ z ∈ h, Signed (back[i].remaining * increment n L) z
  bits : auxBits A t (back.take (i+1)) h ≤ recordLimit n d * tapeUnit n L
  charge : ∀ base, auxVolume base (back.take (i+1)) ≤ recordLimit n d * 3

theorem cursor (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true)
    (fields : ∀ g ∈ back.reverse, FrameFields A t L g)
    (hi : i < back.length)
    (mem : h ∈ (joint fair A t (confidence n) (back.take (i+1))).support) :
    Cursor A t d L back i hi h := by
  obtain ⟨len,child,le,rows,counter,payload,scanned,words⟩ := prefix_bounds law ok hi mem
  have eq : (back[i] :: (back.take i).reverse).reverse = back.take (i+1) := by
    rw [List.reverse_cons, List.reverse_reverse, List.take_succ_eq_append_getElem hi]
  have part : ∀ g ∈ back[i] :: (back.take i).reverse, FrameFields A t L g := by
    intro g hg
    apply fields
    rw [SpineLaw.split_at hi]
    exact List.mem_append_right _ hg
  have member := mem
  rw [← eq] at member
  obtain ⟨_,signed,all,bits⟩ := trace_bounds (prefix_trace law hi) part member rfl
  rw [eq] at bits
  exact ⟨(prefix_iff hi).mp mem,len,child,le,rows,counter,payload,scanned,words,signed,all,
    bits.trans (Nat.mul_le_mul_right _ ((prefix_total ..).trans (records_le law ok))),
    fun base => (prefix_total ..).trans (counts law ok base).volume⟩

/-- Readiness of the next *shared* sample on exactly the live outcome.
All supported rows, including losses and timeouts, obey the increment. -/
theorem cursor_step (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true)
    (fields : ∀ g ∈ back.reverse, FrameFields A t L g)
    (hi : i+1 < back.length)
    (mem : h ∈ (joint fair A t (confidence n) (back.take (i+1))).support) :
    let f := back[i+1]
    let g := back[i]
    let r := SpineLaw.marks (Projector.image A g.start) (RationalChart.projectOff A g.start t)
      g.variance n g.result (top h)
    r.bits ≤ markLimit n L ∧
    (∀ x, ForestBound.Fits ((g.remaining+1) * increment n L) (r.sample x)) ∧
    auxTape A t g (top h) ≤ rows n (confidence n) g.cols * tapeUnit n L ∧
    ∀ z ∈ (SpineLaw.kernel fair A t (confidence n) f g (top h)).support,
      Signed (f.remaining * increment n L) z ∧ Cursor A t d L back (i+1) hi (z :: h) := by
  intro f g r
  have cur := cursor law ok fields (Nat.lt_of_succ_lt hi) mem
  have data := fields _ (frame_at (Nat.lt_of_succ_lt hi))
  obtain ⟨bits,sample⟩ := mark_bound data cur.table.length cur.signed
  rw [Nat.succ_mul]
  refine ⟨bits,sample,(emit_bounds data cur.table.length cur.signed f).1,?_⟩
  intro z hz
  have later := cursor law ok fields hi ((prefix_step_iff hi).mpr ⟨mem,hz⟩)
  exact ⟨later.signed,later⟩

end CVPRelease.SpineBudget
