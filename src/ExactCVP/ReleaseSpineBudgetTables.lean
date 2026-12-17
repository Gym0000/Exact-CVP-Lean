import ExactCVP.ReleaseSpineBudgetCounts

/-!
# Shared tables on the support of the reversed experiment

Each entry in the history is a child table captured once. A projection
of the joint draw gives its typed law. The sum below counts even the
terminal row but charges no coefficient word for it.
-/

namespace CVPRelease.SpineBudget

open CVPBase (gsLengthSq)
open Spine (Frame Trace)
open SpineLaw (Agreement edges rank confidence joint finalTable History Table Width
  top terminal erase read kernel)
open ForestCost (total rows indexCap)
open RecPlan (fair)
open RationalChart (projectOff)

variable {p n b d l i : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {fs back pre post : List (Frame n)} {f g : Frame n} {h : History} {ys : Table}

/-- One scan of every shared row, including occurrences of zero-width rows. -/
def scans (h : History) := total List.length h

def words (h : History) := total (total List.length) h

theorem table_words (z : Table) : total List.length z = z.flatten.length := by
  rw [ForestCost.total_eq, List.length_flatten]

theorem flatten_length (w : Width l ys) : ys.flatten.length = ys.length * l := by
  have eq := SpineLaw.flatten_erase (read l ys)
  rw [SpineLaw.erase_read w] at eq
  rw [eq, ForestArgs.rowWords_length, SpineLaw.read, List.length_map]

/-- All dimensions and lengths refer to the same table, with no assumed
lower bound on its cardinality. -/
structure TableSize (n b l : ℕ) (ys : Table) : Prop where
  width : Width l ys
  roundtrip : erase (read l ys) = ys
  length : ys.length ≤ rows n b l
  counter : ys.length.size ≤ indexCap n b l
  payload : ys.flatten.length = ys.length * l
  nodup : (read l ys).Nodup

/-- The dependent rank used by the recursive caller. -/
def localRank (A : Spec.Basis p n) (f : Frame n) :=
  f.cols - (Projector.step (Projector.image A f.start) f.variance n).cut.val

/-- Typed membership and the exact erased row order at a backward cursor. -/
structure Child (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ) (f : Frame n)
    (ys : Table) : Prop extends TableSize n b f.remaining ys where
  dimension : localRank A f = f.remaining
  supported : read (localRank A f) ys ∈ (RecPlan.build fair n b (Projector.image A f.start)
    (projectOff A f.start t) f.variance).support

theorem tableSize_of_build {m : ℕ} {B : Spec.Basis p m} {y : Fin p → ℚ}
    (dim : m - (Projector.step B q n).cut.val = l) (w : Width l ys)
    (hy : read (m - (Projector.step B q n).cut.val) ys ∈
      (RecPlan.build fair n b B y q).support) : TableSize n b l ys := by
  subst l
  have len := RecursiveWidth.build_length hy
  rw [SpineLaw.read, List.length_map] at len
  have cnt := ForestCost.bits_le (n := n) (b := b)
    (m := m - (Projector.step B q n).cut.val) len
  rw [ScalarBounds.bits_eq_size] at cnt
  exact ⟨w, SpineLaw.erase_read w, len, cnt, flatten_length w,
    (ForestCost.build_output B y q n b hy).1⟩

theorem suffix_mem (split : back.reverse = pre ++ f :: post)
    (mem : h ∈ (joint fair A t b back).support) :
    h.drop pre.length ∈ (joint fair A t b (f :: post).reverse).support := by
  rw [← SpineLaw.joint_drop A t b pre f post, ← split, List.reverse_reverse]
  exact (PMF.mem_support_map_iff ..).mpr ⟨_, mem, rfl⟩

theorem head_width (tr : Trace (gsLengthSq A) n (f :: post))
    (mem : h ∈ (joint fair A t b (f :: post).reverse).support) :
    Width f.remaining (top h) := by
  cases (SpineLaw.joint_shape tr mem).1 with
  | cons w _ => exact w

theorem child (law : Agreement A t q b back) (split : back.reverse = pre ++ f :: post)
    (mem : h ∈ (joint fair A t b back).support) :
    Child A t b f (top (h.drop pre.length)) := by
  have tr := law.trace
  rw [split] at tr
  have tail := SpineLaw.trace_tail tr
  have dim := SpineLaw.child_rank (tail.context f List.mem_cons_self)
  have w := head_width tail (suffix_mem split mem)
  have typed : read (localRank A f) (top (h.drop pre.length)) ∈
      (RecPlan.build fair n b (Projector.image A f.start)
        (projectOff A f.start t) f.variance).support := by
    rw [← law.table split]
    exact (PMF.mem_support_map_iff ..).mpr ⟨_, mem, rfl⟩
  exact ⟨tableSize_of_build dim w typed, dim, typed⟩

/-- The list call reads the very first table of this history. -/
theorem parent_table (law : Agreement A t q b back) (mem : h ∈ (joint fair A t b back).support) :
    TableSize n b (rank A q) (top h) ∧
    read (rank A q) (top h) ∈ (RecPlan.build fair n b A t q).support := by
  have live : top h ∈ (finalTable fair A t b back).support := by
    rw [← SpineLaw.top_joint]
    exact (PMF.mem_support_map_iff ..).mpr ⟨_,mem,rfl⟩
  have typed : read (rank A q) (top h) ∈ (RecPlan.build fair n b A t q).support := by
    rw [← law.typed]
    exact (PMF.mem_support_map_iff ..).mpr ⟨_,live,rfl⟩
  rw [law.live] at live
  obtain ⟨z,_,eq⟩ := (PMF.mem_support_map_iff ..).mp live
  have w : Width (rank A q) (top h) := eq ▸ SpineLaw.width_erase z
  exact ⟨tableSize_of_build rfl w typed,typed⟩

/-- One actual conditional transition. Both tables are recovered from the
same history, and the equation retains the entire deeper suffix. -/
theorem shared (split : back.reverse = pre ++ f :: g :: post)
    (mem : h ∈ (joint fair A t b back).support) :
    let old := h.drop (pre.length+1)
    let cur := h.drop pre.length
    cur = top cur :: old ∧ top cur ∈ (kernel fair A t b f g (top old)).support := by
  have part := suffix_mem split mem
  rw [SpineLaw.joint_bind] at part
  obtain ⟨rest,_,hy⟩ := (PMF.mem_support_bind_iff ..).mp part
  obtain ⟨z,hz,eq⟩ := (PMF.mem_support_map_iff ..).mp hy
  have eq' : h.drop (pre.length+1) = rest := by
    rw [← List.drop_drop, ← eq]
    rfl
  dsimp only
  rw [eq', ← eq]
  exact ⟨rfl,hz⟩

theorem kernel_rows {z : Table} (mem : ys ∈ (kernel fair A t b f g z).support) :
    ys.length ≤ rows n b g.cols := by
  obtain ⟨u,hu,rfl⟩ := SpineLaw.kernel_support mem
  simp only [SpineLaw.recorded, SpineLaw.issue, PMF.monad_map_eq_map] at hu
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  rw [erase, List.length_map]
  exact TableRows.rows_length _ _ _ _ _ _ _ _ _ x

theorem history_totals (tr : Trace (gsLengthSq A) n fs)
    (mem : h ∈ (joint fair A t b fs.reverse).support) :
    scans h ≤ total (fun e => rows n b e.2.cols) (edges fs.reverse) + 1 ∧
    words h ≤ scans h * n := by
  induction tr generalizing h with
  | last =>
    obtain rfl : h = [terminal] := (PMF.mem_support_pure_iff ..).mp mem
    exact ⟨le_rfl, Nat.zero_le _⟩
  | @more f g rest _ _ _ ih =>
    rw [SpineLaw.joint_bind] at mem
    obtain ⟨tail,ht,hz⟩ := (PMF.mem_support_bind_iff ..).mp mem
    obtain ⟨z,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨rows_le,words_le⟩ := ih ht
    have len := kernel_rows hk
    have sz := flatten_length (SpineLaw.kernel_width hk)
    constructor
    · change z.length + scans tail ≤ _
      rw [edge_step, total_append, ForestCost.total_cons, ForestCost.total]
      dsimp only
      omega
    · change total List.length z + words tail ≤ (z.length + scans tail) * n
      rw [table_words, sz, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le ..)) words_le

/-- All supported tables have small counters, and all scans combined
cost at most the generated records plus the terminal singleton. -/
structure HistoryBounds (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ) (b d : ℕ)
    (back : List (Frame n)) (h : History) : Prop where
  length : h.length = back.length
  last : h.getLast? = some terminal
  shape : List.Forall₂ (fun f z => Width f.remaining z) back.reverse h
  parent : TableSize n b (rank A q) (top h)
  typed : read (rank A q) (top h) ∈ (RecPlan.build fair n b A t q).support
  tables : ∀ {pre f post}, back.reverse = pre ++ f :: post →
    Child A t b f (top (h.drop pre.length))
  links : ∀ {pre f g post}, back.reverse = pre ++ f :: g :: post →
    let old := h.drop (pre.length+1)
    let cur := h.drop pre.length
    cur = top cur :: old ∧ top cur ∈ (kernel fair A t b f g (top old)).support
  rows : scans h ≤ ForestCost.recordBudget n b (residual n d) + 1
  payload : words h ≤ scans h * n

theorem history (law : Agreement A t q b back) (ok : GridSolve.allowed A d q = true)
    (mem : h ∈ (joint fair A t b back).support) : HistoryBounds A t q b d back h := by
  obtain ⟨len,shape,last⟩ := law.shape mem
  obtain ⟨par,typed⟩ := parent_table law mem
  have hm := mem
  rw [← List.reverse_reverse back] at hm
  have totals := history_totals law.trace hm
  rw [List.reverse_reverse] at totals
  exact ⟨len,last,shape,par,typed,fun eq => child law eq mem,fun eq => shared eq mem,
    totals.1.trans (Nat.add_le_add_right (records_le law ok) _),totals.2⟩

end CVPRelease.SpineBudget
