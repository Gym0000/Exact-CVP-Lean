import ExactCVP.ReleaseDistinctRowsSteps

/-! # Forward gather from a resident stream of original IDs -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem
open Edge (ExactRun)
open Split (IntTable)

variable {W : Window} {m v : Mem} {n k p src ids dst t : ℕ}
variable {Y : IntTable n p} {ys : List (Fin n)}

theorem row_sub (base p : ℕ) (i : Fin n) :
    rg (base+i.val*p) p ⊆ rg base (n*p) :=
  rg_subset (Nat.le_add_right ..) (by have := Edge.row_end i p; omega)

theorem GatherInput.keep (h : GatherInput src ids dst Y ys m)
    (lay : GatherLayout W src ids dst n ys.length p)
    (fr : SameOutside (gatherWrites dst ys.length p) m v) :
    GatherInput src ids dst Y ys v := by
  have high := lay.dest.high
  have reg (r : ℕ) (lo : r = 22 ∨ 200 ≤ r) (hi : r < 256) :=
    fr r (by rw [mem_gatherWrites]; omega)
  refine ⟨⟨(reg _ (by decide) (by decide)).trans h.args.source,
    (reg _ (by decide) (by decide)).trans h.args.stride,
    (reg _ (by decide) (by decide)).trans h.args.stream,
    (reg _ (by decide) (by decide)).trans h.args.count,
    (reg _ (by decide) (by decide)).trans h.args.dest⟩, ?_, ?_⟩
  · intro i j
    have lo := lay.source.high
    have free := Finset.disjoint_left.mp lay.sourceFree (Edge.row_mem src i j)
    rw [mem_rg] at free
    exact (fr _ (by rw [mem_gatherWrites]; omega)).trans (h.table i j)
  · intro j
    have lo := lay.stream.high
    have free := Finset.disjoint_left.mp lay.idsFree
      (show ids+j.val ∈ rg ids ys.length from mem_rg.mpr (by omega))
    rw [mem_rg] at free
    exact (fr _ (by rw [mem_gatherWrites]; omega)).trans (h.read j)

/-- A visit overwrites just one row in high memory. The returned
count in 22 and the outer unit in 23 are both live across the visit. -/
def visitWrites (b p : ℕ) := ({20, 21} : Finset ℕ) ∪ copyWrites b p

theorem mem_visitWrites {a b : ℕ} :
    a ∈ visitWrites b p ↔
      a = 20 ∨ a = 21 ∨ (24 ≤ a ∧ a < 28) ∨ a = 256 ∨ b ≤ a ∧ a < b+p := by
  simp only [visitWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_copyWrites, or_assoc]

theorem visit_sub (dst p : ℕ) (j : Fin k) :
    visitWrites (dst+j.val*p) p ⊆ gatherWrites dst k p := by
  intro a ha
  have := Edge.row_end j p
  rw [mem_visitWrites] at ha
  rw [mem_gatherWrites]
  omega

theorem visit_exact (lay : GatherLayout W src ids dst n ys.length p)
    (input : GatherInput src ids dst Y ys m) (hn : n ≤ W.hi)
    (fit : Edge.FitsTable (W.env 0).width Y) (j : Fin ys.length)
    (rank : j.val + (t+1) = ys.length) (rem : m 20 = ((t+1 : ℕ) : ℤ)) (one : m 23 = 1) :
    ∃ v, ExactRun W visit m v (visitTicks p) (visitWrites (dst+j.val*p) p) ∧
      v 20 = (t : ℤ) ∧ Edge.RowAt v (dst+j.val*p) (Y (ys.get j)) := by
  let i := ys.get j
  obtain ⟨s, first, left, idx, val⟩ := pick_exact lay.stream input.args j i hn rank rem one (input.read j)
  have small : ({20, 21, 24} : Finset ℕ) ⊆ gatherRegs := by decide
  have data := input.keep lay (first.frame.mono (small.trans Finset.subset_union_left))
  obtain ⟨u, next, cur⟩ := point_exact lay data.args i j hn
    ((first.frame _ (by decide)).trans one) val idx
  have sub : rowRegs ⊆ gatherRegs := Finset.subset_union_right
  have rows := data.keep lay (next.frame.mono (sub.trans Finset.subset_union_left))
  have free := Disjoint.mono (row_sub src p i) (row_sub dst p j) lay.sourceFree
  obtain ⟨v, copy, post⟩ := copyRow_exact (lay.rows i j) free (fit i) cur (rows.table i)
  have sub₁ : ({20, 21, 24} : Finset ℕ) ⊆ visitWrites (dst+j.val*p) p := by
    simp [Finset.insert_subset_iff, mem_visitWrites]
  have sub₂ : rowRegs ⊆ copyWrites (dst+j.val*p) p := Finset.subset_union_left
  have path := (first.enlarge sub₁).seq (((next.enlarge sub₂).seq copy).enlarge
    Finset.subset_union_right)
  have high := lay.dest.high
  have same := copy.frame 20 (by rw [mem_copyWrites]; omega)
  exact ⟨v, path, same.trans ((next.frame _ (by decide)).trans left), post⟩

structure Gathering (src ids dst : ℕ) (Y : IntTable n p) (ys : List (Fin n))
    (t : ℕ) (m : Mem) : Prop where
  input : GatherInput src ids dst Y ys m
  rem : m 20 = (t : ℤ)
  one : m 23 = 1
  written : ∀ j : Fin ys.length, j.val+t < ys.length →
    Edge.RowAt m (dst+j.val*p) (Y (ys.get j))

theorem Gathering.control (h : Gathering src ids dst Y ys t m)
    (lay : GatherLayout W src ids dst n ys.length p) :
    Gathering src ids dst Y ys t (m.update ctl 1) := by
  have ctrl : ctl ∈ gatherWrites dst ys.length p := Finset.mem_union_left _ (by decide)
  have fr := (SameOutside.refl _ m).update ctrl 1
  refine ⟨h.input.keep lay fr, ?_, ?_, ?_⟩
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.rem
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.one
  · intro j hj c
    have high := lay.dest.high
    have ne : dst+j.val*p+c.val ≠ ctl := by change dst+j.val*p+c.val ≠ 256; omega
    simp [Finsupp.update_apply, ne, h.written j hj c]

theorem Gathering.step (h : Gathering src ids dst Y ys (t+1) m)
    (lay : GatherLayout W src ids dst n ys.length p) (hn : n ≤ W.hi)
    (fit : Edge.FitsTable (W.env 0).width Y) (ht : t < ys.length) :
    ∃ v, ExactRun W visit m v (visitTicks p) (gatherWrites dst ys.length p) ∧
      Gathering src ids dst Y ys t v := by
  let j : Fin ys.length := ⟨ys.length-(t+1), by omega⟩
  have rank : j.val + (t+1) = ys.length := by dsimp [j]; omega
  obtain ⟨v, path, left, row⟩ := visit_exact lay h.input hn fit j rank h.rem h.one
  have large := path.enlarge (visit_sub dst p j)
  have high := lay.dest.high
  have same := path.frame 23 (by rw [mem_visitWrites]; omega)
  refine ⟨v, large, h.input.keep lay large.frame, left, same.trans h.one, ?_⟩
  intro i hi
  by_cases eq : i.val = j.val
  · rw [Fin.ext eq]
    exact row
  · intro c
    have earlier := Nat.mul_le_mul_right p (show i.val+1 ≤ j.val by omega)
    rw [Nat.succ_mul] at earlier
    exact (path.frame _ (by rw [mem_visitWrites]; omega)).trans (h.written i (by omega) c)

/-- Exact nested-loop cost and prefix certificate for any ID stream,
including streams that repeat the same ID. -/
theorem gather_exact (lay : GatherLayout W src ids dst n ys.length p)
    (input : GatherInput src ids dst Y ys m) (hn : n ≤ W.hi)
    (fit : Edge.FitsTable (W.env 0).width Y) :
    ∃ v, ExactRun W gather m v (gatherTicks ys.length p) (gatherWrites dst ys.length p) ∧
      GatherInput src ids dst Y ys v ∧ Materialized v dst (ys.map Y) := by
  obtain ⟨s, first, one, rem⟩ := init_exact lay.stream input.args.count
  have init := first.enlarge (show gatherRegs ⊆ gatherWrites dst ys.length p from
    Finset.subset_union_left)
  have start : Gathering src ids dst Y ys ys.length s :=
    ⟨input.keep lay init.frame, rem, one, fun _ hj => by omega⟩
  have ctrl : ctl ∈ gatherWrites dst ys.length p := Finset.mem_union_left _ (by decide)
  obtain ⟨v, loop, post, _⟩ := ExactRun.countdown (r := 20) (b := visit)
    (I := Gathering src ids dst Y ys) (ticks := visitTicks p) lay.stream.room ctrl
    lay.stream.count (fun _ _ h => h.rem) (fun _ _ h => h.control lay)
    (fun _ _ ht h => h.step lay hn fit ht) start
  refine ⟨v, init.seq loop, post.input, by simpa using post.input.args.count, ?_⟩
  intro j
  have hj : j.val < ys.length := by simpa using j.isLt
  simpa [List.get_eq_getElem] using post.written ⟨j.val, hj⟩ hj

theorem gather_run (lay : GatherLayout W src ids dst n ys.length p)
    (input : GatherInput src ids dst Y ys m) (hn : n ≤ W.hi)
    (fit : Edge.FitsTable (W.env 0).width Y) :
    Runs W gather m (gatherTicks ys.length p) (gatherWrites dst ys.length p)
      (fun v => GatherInput src ids dst Y ys v ∧ Materialized v dst (ys.map Y)) := by
  obtain ⟨_, path, post⟩ := gather_exact lay input hn fit
  exact path.runs post

#print axioms visit_exact
#print axioms gather_exact
#print axioms gather_run

end CVPRelease.DistinctRows
