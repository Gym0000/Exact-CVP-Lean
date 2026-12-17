import ExactCVP.ReleaseDistinctRowsRun

/-! # Keeping side records by a signed key projection -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem
open Split (IntTable)

variable {W : Window} {m v u : Mem} {n d w p k src : ℕ} {B : Bases}
variable {X : IntTable n d} {Y : IntTable n p}

def mappedTicks (n d w p : ℕ) := selectTicks n d w + gatherTicks n p

structure MappedResult (m : Mem) (B : Bases) (src w : ℕ) (X : IntTable n d)
    (Y : IntTable n p) (v : Mem) : Prop where
  saved : Preserved B n d (chosen w X).length p m v
  frame : SameOutside (mappedWrites B n (chosen w X).length p) m v
  selected : Selection m B w X v
  keyInput : Edge.TableAt v B.source X
  payload : GatherInput src B.ids B.dest Y (chosen w X) v
  order : (chosen w X).map X = TableRows.distinct (List.ofFn X)
  rows : Materialized v B.dest ((chosen w X).map Y)

theorem mapped_sub : mappedWrites B n k p ⊆ writes B n k p :=
  Finset.union_subset Finset.subset_union_left
    (Finset.subset_union_right.trans Finset.subset_union_right)

theorem mappedRows_run_precise (lay : Layout W B n d p) (input : Input B w X m)
    (fit : Edge.FitsTable w X) (hw : width n d w ≤ W.width) (pay : PayloadLayout W B src n p)
    (data : Payload src Y m) (wide : Edge.FitsTable (W.env 0).width Y) :
    Runs W mappedRows m (selectTicks n d w + gatherTicks (chosen w X).length p)
      (mappedWrites B n (chosen w X).length p) (MappedResult m B src w X Y) := by
  apply (selectIDs_run lay input fit hw).seq
  intro v fr sel
  have dest := (lay.select_reg fr 217 (by decide) (by decide)).trans input.args.dest
  have side : Payload src Y v :=
    ⟨(lay.select_reg fr 218 (by decide) (by decide)).trans data.base,
     (lay.select_reg fr 219 (by decide) (by decide)).trans data.stride,
     pay.select_table fr data.table⟩
  apply (gather_selected lay pay sel side dest wide).result
  rintro z path ⟨output, resident, mat⟩
  have saved := preserved lay (chosen_length w X) ((fr.union_trans path).mono mapped_sub)
  exact ⟨saved, fr.union_trans path, output, saved.table input.table, resident, chosen_order fit, mat⟩

theorem mappedRows_run (lay : Layout W B n d p) (input : Input B w X m)
    (fit : Edge.FitsTable w X) (hw : width n d w ≤ W.width) (pay : PayloadLayout W B src n p)
    (data : Payload src Y m) (wide : Edge.FitsTable (W.env 0).width Y) :
    Runs W mappedRows m (mappedTicks n d w p) (mappedWrites B n n p) (MappedResult m B src w X Y) := by
  have len := chosen_length w X
  apply (mappedRows_run_precise lay input fit hw pay data wide).mono _ _ (fun _ _ h => h)
  · unfold mappedWrites gatherWrites
    exact Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (Nat.mul_le_mul_right p len)))
  · unfold mappedTicks
    rw [gather_rate, gather_rate]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _) _

variable {α : Type*}

/-- Any record representation in p signed words. The comparison is
required to agree with the d signed columns only on this particular input.
The returned ID names the entire original record, even for a lossy encoding. -/
theorem mappedRows_filter_run (xs : List α) (encode : α → Fin p → ℤ)
    (r : α → α → Prop) [DecidableRel r] {A : IntTable xs.length d}
    (eq : ∀ i j, A i ≠ A j ↔ r (xs.get i) (xs.get j))
    (lay : Layout W B xs.length d p) (input : Input B w A m)
    (fit : Edge.FitsTable w A) (hw : width xs.length d w ≤ W.width)
    (pay : PayloadLayout W B src xs.length p) (data : Payload src (encode ∘ xs.get) m)
    (wide : Edge.FitsTable (W.env 0).width (encode ∘ xs.get)) :
    Runs W mappedRows m (mappedTicks xs.length d w p) (mappedWrites B xs.length xs.length p)
      (fun v => MappedResult m B src w A (encode ∘ xs.get) v ∧
        (chosen w A).map xs.get = xs.pwFilter r ∧ StableLast.Indexes v B.ids xs.get r (xs.pwFilter r) ∧
        Materialized v B.dest ((xs.pwFilter r).map encode) ∧
        List.ofFn (Edge.tableView v B.dest (v 22).toNat p) = (xs.pwFilter r).map encode) := by
  have cmp := fun i j => (not_congr (PackRows.keys_eq_iff fit i j)).trans (eq i j)
  have order : (chosen w A).map xs.get = xs.pwFilter r := StableLast.map_get_pwFilter xs r cmp
  apply (mappedRows_run lay input fit hw pay data wide).result
  intro v _ h
  have mat := h.rows
  rw [← List.map_map, order] at mat
  exact ⟨h, order, h.selected.output.indexes xs.get (fun i j => (cmp i j).mp) order, mat, mat.view⟩

/-- In particular, compare a signed projection and transfer all the
fields of the final occurrence. The two tables have independent strides. -/
theorem mappedRows_projection_run (xs : List α) (project : α → Fin d → ℤ)
    (encode : α → Fin p → ℤ) (lay : Layout W B xs.length d p)
    (input : Input B w (project ∘ xs.get) m) (fit : Edge.FitsTable w (project ∘ xs.get))
    (hw : width xs.length d w ≤ W.width) (pay : PayloadLayout W B src xs.length p)
    (data : Payload src (encode ∘ xs.get) m)
    (wide : Edge.FitsTable (W.env 0).width (encode ∘ xs.get)) :
    Runs W mappedRows m (mappedTicks xs.length d w p) (mappedWrites B xs.length xs.length p)
      (fun v => let kept := xs.pwFilter (fun x y => List.ofFn (project x) ≠ List.ofFn (project y))
                MappedResult m B src w (project ∘ xs.get) (encode ∘ xs.get) v ∧
                (chosen w (project ∘ xs.get)).map xs.get = kept ∧
                StableLast.Indexes v B.ids xs.get (fun x y => project x ≠ project y) kept ∧
                Materialized v B.dest (kept.map encode) ∧
                List.ofFn (Edge.tableView v B.dest (v 22).toNat p) = kept.map encode) := by
  let r := fun x y => List.ofFn (project x) ≠ List.ofFn (project y)
  apply (mappedRows_filter_run xs encode r (fun _ _ => not_congr List.ofFn_inj.symm)
    lay input fit hw pay data wide).result
  rintro v _ ⟨h, order, _, mat, view⟩
  exact ⟨h, order, h.selected.output.indexes (r := fun x y => project x ≠ project y) xs.get
    (fun i j => (not_congr (PackRows.keys_eq_iff fit i j)).mp) order, mat, view⟩

#print axioms mappedTicks
#print axioms mappedRows_run
#print axioms mappedRows_filter_run
#print axioms mappedRows_projection_run

end CVPRelease.DistinctRows
