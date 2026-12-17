import ExactCVP.ReleaseSpineBudgetCut

/-!
# The two controller modes

Counts refer to occurrences in the reader. The address function can be
chosen after observing a history. Neither counters nor the total charge
depend on the chosen addresses.
-/

namespace CVPRelease.SpineBudget

open Spine (Frame)
open SpineLaw (Agreement confidence edges rank)
open ForestCost (total rows treeCap recordBudget)
open ForestArgs (Args emitArgs listArgs)

variable {p n b d a i l addr : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {back : List (Frame n)} {f g : Frame n}

abbrev Edge (n : ℕ) := Frame n × Frame n

/-- One controller call for each edge, in the order of the left fold. -/
def emitted (base : Frame n → ℕ) (e : Edge n) : Args :=
  emitArgs n e.2.cols e.2.result.index (base e.2)

/-- The public list call uses the initial search index and confidence four. -/
def original (A : Spec.Basis p n) (q : ℚ) (d a addr : ℕ) : Args :=
  listArgs n d a (Projector.step A q n).index addr

def items (x : Args) := x.arrivals + x.cap + 1

def volume (x : Args) := items x * x.reps

def auxVolume (base : Frame n → ℕ) (back : List (Frame n)) :=
  total (fun e => volume (emitted base e)) (edges back)

def listVolume (n d a : ℕ) := volume (listArgs n d a 0 0)

def recordLimit (n d : ℕ) := recordBudget n (confidence n) (residual n d)

def treeLimit (n d : ℕ) := Cover.repetitions (residual n d) (Regime.pad n) (confidence n)

/-- The expression in the register loop has exactly this multiplicity. -/
theorem batch_volume (x : Args) :
    let batch := ForestLoop.Batch.fromArgs x
    volume x = (batch.k + batch.cap + 1) * batch.count := rfl

theorem header_volume {x : Args} {m : ForestArgs.Mem} (h : ForestArgs.Header x m) :
    ((m 103).toNat + (m 116).toNat + 1) * (m 119).toNat = volume x := by
  rw [h.records, h.limit, h.remaining]
  rfl

theorem slots_le (x : Args) : x.slots ≤ volume x := by
  rw [Args.slots, volume, mul_comm x.reps]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans (Nat.le_succ _))

theorem volume_pos (x : Args) : 0 < volume x := Nat.mul_pos (Nat.succ_pos _) x.reps_pos

theorem emit_eq (n l i addr : ℕ) :
    let x := emitArgs n l i addr
    x.arrivals = treeCap n l ∧ x.cap = treeCap n l ∧
    x.reps = Cover.repetitions l (Regime.pad n) (confidence n) ∧
    x.slots = rows n (confidence n) l ∧
    volume x = 2 * rows n (confidence n) l + x.reps := by
  intro x
  obtain ⟨k,c⟩ := ForestArgs.emit_caps (n := n) (l := l) (i := i) (f := addr)
  have hk : x.arrivals = treeCap n l := k
  have hc : x.cap = treeCap n l := c
  have hr : x.reps = Cover.repetitions l (Regime.pad n) (confidence n) := rfl
  refine ⟨hk,hc,hr,by rw [Args.slots,hc,hr]; rfl,?_⟩
  rw [volume, items, hk, hc, hr, rows]
  ring

theorem emit_le (n l i addr : ℕ) :
    volume (emitArgs n l i addr) ≤ rows n (confidence n) l * 3 := by
  obtain ⟨_,_,hr,_,eq⟩ := emit_eq n l i addr
  have le : (emitArgs n l i addr).reps ≤ rows n (confidence n) l := by
    rw [hr, rows]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

theorem original_eq (A : Spec.Basis p n) (q : ℚ) (d a addr : ℕ) :
    let x := original A q d a addr
    x.arrivals = 2^(n-d+4*Regime.pad n) ∧ x.cap = 2^(a+19*d+4*Regime.pad n) ∧
    x.reps = ForestInput.count n 4 ∧ volume x = listVolume n d a := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem original_valid (hn : 0 < n) (ok : GridSolve.allowed A d q = true) :
    (original A q d a addr).Valid := by
  have := (filter_cut ok).2.1
  exact ForestArgs.list_valid hn (by omega)

theorem listVolume_eq (n d a : ℕ) :
    listVolume n d a =
      (2^(n-d+4*Regime.pad n) + 2^(a+19*d+4*Regime.pad n) + 1) * (32*(n+6)) := rfl

theorem recordLimit_le (n d : ℕ) : recordLimit n d ≤ 2 * rowLimit n d := Nat.sub_le ..

/-- A single emission, including the local rank and the exact allocation. -/
structure Emission (n d : ℕ) (f g : Frame n) (x : Args) : Prop where
  link : Spine.Follows f g
  rank : g.cols = f.remaining
  drop : g.remaining < g.cols
  saved : g.cols ≤ residual n d
  start : 16*d ≤ g.start
  valid : x.Valid
  index : 0 < g.result.index ∧ g.result.index ≤ (Regime.logarithm n)^3
  levels : x.j+1 = 24 * Regime.logarithm n * g.result.index
  arrivals : x.arrivals = treeCap n g.cols
  cap : x.cap = treeCap n g.cols
  trees : x.reps = Cover.repetitions g.cols (Regime.pad n) (confidence n)
  slots : x.slots = rows n (confidence n) g.cols
  frontier : x.frontier = x.f + rows n (confidence n) g.cols * g.cols
  arrival_le : x.arrivals ≤ treeCap n (residual n d)
  cap_le : x.cap ≤ treeCap n (residual n d)
  reps_le : x.reps ≤ treeLimit n d
  slots_le : x.slots ≤ rowLimit n d
  volume_le : volume x ≤ rows n (confidence n) g.cols * 3

theorem emission (law : Agreement A t q b back) (ok : GridSolve.allowed A d q = true)
    (e : (f,g) ∈ edges back) (addr : ℕ) :
    Emission n d f g (emitArgs n g.cols g.result.index addr) := by
  obtain ⟨link,_,hg,pos,drop,_,le,start⟩ := edge_rank law ok e
  have hn := pos.trans_le (Nat.sub_le n g.start)
  obtain ⟨lo,hi,dep⟩ := SpineLaw.index_bounds (law.trace.context _ hg) hn
  obtain ⟨k,c,r,s,_⟩ := emit_eq n g.cols g.result.index addr
  have mono : treeCap n g.cols ≤ treeCap n (residual n d) := by
    rw [ForestCost.treeCap_eq, ForestCost.treeCap_eq]
    gcongr
  refine ⟨link,link.cols,drop,le,start,ForestArgs.emit_valid hn,⟨lo,hi⟩,dep,k,c,r,s,?_,
    k.trans_le mono,c.trans_le mono,?_,s.trans_le (ForestCost.rows_mono _ _ le),emit_le ..⟩
  · rw [Args.frontier, s]
    rfl
  · rw [r, treeLimit, Cover.repetitions_eq, Cover.repetitions_eq]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Deterministic totals, valid simultaneously at all base addresses.
The geometric count includes every raw slot, even if no row survives. -/
structure Counts (n d : ℕ) (back : List (Frame n)) (base : Frame n → ℕ) : Prop where
  length : (edges back).length ≤ residual n d
  each : ∀ e ∈ edges back, Emission n d e.1 e.2 (emitted base e)
  arrivals : total (fun e => (emitted base e).arrivals) (edges back) ≤
    residual n d * treeCap n (residual n d)
  caps : total (fun e => (emitted base e).cap) (edges back) ≤
    residual n d * treeCap n (residual n d)
  trees : total (fun e => (emitted base e).reps) (edges back) ≤ residual n d * treeLimit n d
  slots : total (fun e => (emitted base e).slots) (edges back) ≤ recordLimit n d
  volume : auxVolume base back ≤ recordLimit n d * 3

theorem counts (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true) (base : Frame n → ℕ) : Counts n d back base := by
  have len := (count law).2.trans (filter_cut ok).2.2
  have all (e : Edge n) (he : e ∈ edges back) : Emission n d e.1 e.2 (emitted base e) :=
    emission law ok he _
  have bound := records_le law ok
  refine ⟨len,all,?_,?_,?_,?_,?_⟩
  · exact (ForestCost.total_bound fun e he => (all e he).arrival_le).trans
      (Nat.mul_le_mul_right _ len)
  · exact (ForestCost.total_bound fun e he => (all e he).cap_le).trans
      (Nat.mul_le_mul_right _ len)
  · exact (ForestCost.total_bound fun e he => (all e he).reps_le).trans
      (Nat.mul_le_mul_right _ len)
  · exact (ForestCost.total_le fun e he => (all e he).slots.le).trans bound
  · exact (ForestCost.total_factor fun e he => (all e he).volume_le).trans
      (Nat.mul_le_mul_right _ bound)

end CVPRelease.SpineBudget
