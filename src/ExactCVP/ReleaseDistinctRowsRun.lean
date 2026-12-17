import ExactCVP.ReleaseDistinctRowsFrame

/-! # End-to-end signed row materialization -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem
open Split (IntTable)

variable {W : Window} {m v u : Mem} {n d w p k src : ℕ} {B : Bases}
variable {X : IntTable n d} {Y : IntTable n p}

def ticksFor (n d w k : ℕ) := selectTicks n d w + (3 + gatherTicks k d)
def ticks (n d w : ℕ) := ticksFor n d w n

/-- The returned rows and ID stream describe the *same* ordered list.
The entry memory appears in the assertions about both unused tails. -/
structure Result (m : Mem) (B : Bases) (w : ℕ) (X : IntTable n d) (v : Mem) : Prop where
  saved : Preserved B n d (chosen w X).length d m v
  selected : Selection m B w X v
  original : GatherInput B.source B.ids B.dest X (chosen w X) v
  order : (chosen w X).map X = TableRows.distinct (List.ofFn X)
  rows : Materialized v B.dest (TableRows.distinct (List.ofFn X))
  indexes : StableLast.Indexes v B.ids X (· ≠ ·) (TableRows.distinct (List.ofFn X))

theorem Materialized.view {dst : ℕ} {xs : List (Fin p → ℤ)} (h : Materialized v dst xs) :
    List.ofFn (Edge.tableView v dst (v 22).toNat p) = xs := by
  rw [h.count, Int.toNat_natCast]
  have eq : Edge.tableView v dst xs.length p = xs.get := funext fun i => funext (h.table i)
  rw [eq, List.ofFn_get]

theorem Result.view (h : Result m B w X v) :
    List.ofFn (Edge.tableView v B.dest (v 22).toNat d) = TableRows.distinct (List.ofFn X) :=
  h.rows.view

/-- Each physical ID designates the last occurrence of the row copied
from the caller's memory at that same rank. -/
theorem Result.read (h : Result m B w X v) (j : Fin (TableRows.distinct (List.ofFn X)).length) :
    ∃ i : Fin n, v (B.ids+j.val) = (i.val : ℤ) ∧
      (∀ c : Fin d, v (B.dest+j.val*d+c.val) = m (B.source+i.val*d+c.val)) ∧
      X i = (TableRows.distinct (List.ofFn X)).get j ∧ ∀ r, i < r → X i ≠ X r := by
  obtain ⟨i, id, eq, last⟩ := h.indexes.read j
  refine ⟨i, id, ?_, eq, last⟩
  intro c
  rw [h.rows.table j c, ← eq, ← h.original.table i c]
  exact h.saved.source _ (Edge.row_mem B.source i c)

theorem Result.increasing (h : Result m B w X v) (i j : Fin (chosen w X).length) (lt : i < j) :
    v (B.ids+i.val) < v (B.ids+j.val) :=
  h.selected.output.increasing i j lt

/-- The output footprint stops at the actual number of selected rows,
including in the prefix assertion of Runs. -/
theorem distinctRows_run_precise (lay : Layout W B n d d) (input : Input B w X m)
    (fit : Edge.FitsTable w X) (hw : width n d w ≤ W.width) :
    Runs W distinctRows m (ticksFor n d w (chosen w X).length)
      (writes B n (chosen w X).length d) (Result m B w X) := by
  apply (selectIDs_run lay input fit hw).seq
  intro v fr sel
  apply (alias_run lay input.args hw fr).seq
  rintro u pre ⟨base, stride⟩
  have len := chosen_length w X
  have ready := selection_keep lay len sel (pre.mono Finset.subset_union_left)
  have dest := (pre 217 (by decide)).trans
    ((lay.select_reg fr 217 (by decide) (by decide)).trans input.args.dest)
  have table := lay.payload.select_table fr input.table
  have pay : Payload B.source X u := by
    refine ⟨base, stride, ?_⟩
    intro i j
    have high := lay.sort.pack.sourceHigh
    exact (pre _ (by simp only [aliasWrites, Finset.mem_insert, Finset.mem_singleton]
                     omega)).trans (table i j)
  have wide : w ≤ (W.env 0).width := by
    have := (lay.packWidth hw).1
    unfold PackRows.wordWidth at this
    omega
  apply (gather_selected lay lay.payload ready pay dest (fun i j => (fit i j).trans wide)).result
  rintro z path ⟨output, data, mat⟩
  have order := chosen_order fit
  rw [order] at mat
  exact ⟨preserved lay len (fr.union_trans (pre.union_trans path)), output, data, order, mat,
    output.output.indexes X (fun i j => (not_congr (PackRows.keys_eq_iff fit i j)).mp) order⟩

theorem ticksFor_le (len : k ≤ n) : ticksFor n d w k ≤ ticks n d w := by
  unfold ticks ticksFor gatherTicks
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _) _) _) _

theorem writes_sub (len : k ≤ n) : writes B n k p ⊆ writes B n n p := by
  have := Nat.mul_le_mul_right p len
  intro a ha
  rw [mem_writes, mem_workspace, mem_rg] at ha ⊢
  omega

/-- Uniform budget and write set known before the selection. -/
theorem distinctRows_run (lay : Layout W B n d d) (input : Input B w X m)
    (fit : Edge.FitsTable w X) (hw : width n d w ≤ W.width) :
    Runs W distinctRows m (ticks n d w) (writes B n n d) (Result m B w X) :=
  (distinctRows_run_precise lay input fit hw).mono (writes_sub (chosen_length w X))
    (ticksFor_le (chosen_length w X)) (fun _ _ h => h)

/-- Raw signed memory, with no logical table supplied separately. -/
theorem distinctRows_from_memory (lay : Layout W B n d d) (args : Args m B n d w)
    (fit : ∀ j < n*d, |m (B.source+j)| < (2 : ℤ)^w) (hw : width n d w ≤ W.width) :
    Runs W distinctRows m (ticks n d w) (writes B n n d)
      (Result m B w (Edge.tableView m B.source n d)) := by
  have fits : Edge.RegionFits m B.source (n*d) w := fun j hj => PackRows.fits_iff.mpr (fit j hj)
  exact distinctRows_run lay ⟨args, fun _ _ => rfl⟩ fits.rows hw

/-- Entry for an arbitrary ordered list of signed rows. -/
theorem distinctRows_list_run (xs : List (Fin d → ℤ)) (lay : Layout W B xs.length d d)
    (input : Input B w xs.get m) (fit : Edge.FitsTable w xs.get)
    (hw : width xs.length d w ≤ W.width) :
    Runs W distinctRows m (ticks xs.length d w) (writes B xs.length xs.length d)
      (fun v => Result m B w xs.get v ∧
        (chosen w xs.get).map xs.get = TableRows.distinct xs ∧
        Materialized v B.dest (TableRows.distinct xs) ∧
        List.ofFn (Edge.tableView v B.dest (v 22).toNat d) = TableRows.distinct xs) := by
  apply (distinctRows_run lay input fit hw).result
  intro v _ h
  exact ⟨h, by simpa using h.order, by simpa using h.rows, by simpa using h.view⟩

#print axioms ticks
#print axioms Result.read
#print axioms distinctRows_run_precise
#print axioms distinctRows_run
#print axioms distinctRows_from_memory
#print axioms distinctRows_list_run

end CVPRelease.DistinctRows
