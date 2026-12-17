import ExactCVP.ReleaseDistinctRowsSelect

/-! # Frames during and after the composite run -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem
open Split (IntTable)

variable {W : Window} {m v u : Mem} {n d w p k src : ℕ} {B : Bases}
variable {X : IntTable n d} {Y : IntTable n p}

/-- Full prefix frame. The unused output part starts at row k.
Additional caller arrays may be in any cells outside the write set. -/
structure Preserved (B : Bases) (n d k p : ℕ) (m v : Mem) : Prop where
  frame : SameOutside (writes B n k p) m v
  source : ∀ a ∈ rg B.source (n*d), v a = m a
  descriptors : ∀ a, 210 ≤ a → a ≤ 217 ∨ 220 ≤ a ∧ a < 256 → v a = m a
  tail : ∀ j, k*p ≤ j → j < n*p → v (B.dest+j) = m (B.dest+j)
  caller : ∀ a, 256 < a → a ∉ workspace B n → a ∉ rg B.dest (k*p) → v a = m a

theorem preserved (lay : Layout W B n d p) (len : k ≤ n)
    (fr : SameOutside (writes B n k p) m v) : Preserved B n d k p m v := by
  have high := lay.dest.high
  have caller : ∀ a, 256 < a → a ∉ workspace B n → a ∉ rg B.dest (k*p) → v a = m a := by
    intro a ha free other
    exact fr _ (by rw [mem_writes, or_iff_right (by omega)]; simp [free, other]; omega)
  refine ⟨fr, ?_, ?_, ?_, caller⟩
  · intro a ha
    have lo := lay.sort.pack.sourceHigh
    have := mem_rg.mp ha
    exact caller a (by omega) (Finset.disjoint_left.mp lay.input_safe ha)
      (fun h => Finset.disjoint_left.mp lay.separate ha (rg_mono (Nat.mul_le_mul_right p len) h))
  · intro a lo hi
    have free : a ∉ workspace B n := fun h => (lay.high h).not_ge (by omega)
    rw [mem_workspace] at free
    exact fr _ (by rw [mem_writes, mem_workspace, mem_rg]; omega)
  · intro j hj jn
    exact caller _ (by omega) (Finset.disjoint_right.mp lay.destFree (mem_rg.mpr (by omega)))
      (by rw [mem_rg]; omega)

theorem Preserved.table (h : Preserved B n d k p m v) (table : Edge.TableAt m B.source X) :
    Edge.TableAt v B.source X :=
  fun i j => (h.source _ (Edge.row_mem B.source i j)).trans (table i j)

theorem Preserved.payload (h : Preserved B n d k p m v) (pay : PayloadLayout W B src n p)
    (len : k ≤ n) (table : Edge.TableAt m src Y) : Edge.TableAt v src Y := by
  intro i j
  have high := pay.area.high
  have cell := Edge.row_mem src i j
  exact (h.caller _ (by omega) (Finset.disjoint_left.mp pay.free cell)
    (fun he => Finset.disjoint_left.mp pay.separate cell
      (rg_mono (Nat.mul_le_mul_right p len) he))).trans (table i j)

/-- Retain *all* of the selection interface through the final two blocks,
including the keys, flags, original IDs, count, pointers and ID tail. -/
theorem selection_keep (lay : Layout W B n d p) (len : k ≤ n)
    (h : Selection m B w X v)
    (fr : SameOutside (aliasWrites ∪ gatherWrites B.dest k p) v u) :
    Selection m B w X u := by
  have high := lay.dest.high
  have reg (r : ℕ) (hr : r = 22 ∨ 200 ≤ r ∧ r ≤ 206) : u r = v r :=
    fr _ (by simp only [Finset.mem_union, aliasWrites, Finset.mem_insert, Finset.mem_singleton,
      mem_gatherWrites]; omega)
  have cell (a : ℕ) (ha : a ∈ workspace B n) : u a = v a := by
    have lo := lay.high ha
    have free := Finset.disjoint_left.mp lay.destFree ha
    rw [mem_rg] at free
    have := Nat.mul_le_mul_right p len
    apply fr
    simp only [Finset.mem_union, aliasWrites, Finset.mem_insert, Finset.mem_singleton,
      mem_gatherWrites]
    omega
  have id (j : ℕ) (hj : j < n) : u (B.ids+j) = v (B.ids+j) :=
    cell _ (mem_workspace.mpr (.inr (.inr (by omega))))
  have a := h.output.args
  refine ⟨⟨⟨(reg _ (by decide)).trans a.work, (reg _ (by decide)).trans a.rows,
    (reg _ (by decide)).trans a.dest⟩, ?_, ?_, (reg _ (by decide)).trans h.output.count, ?_⟩,
    (reg _ (by decide)).trans h.source, ?_, (reg _ (by decide)).trans h.place,
    (reg _ (by decide)).trans h.done⟩
  · intro i
    exact (cell _ (mem_workspace.mpr (.inr (.inl (by omega))))).trans (h.output.flags i)
  · apply Radix.ids_iff.mp
    intro j hj
    exact (id j (hj.trans_le (chosen_length w X))).trans ((Radix.ids_iff.mpr h.output.words) j hj)
  · exact fun j hj jn => (id j jn).trans (h.output.untouched j hj jn)
  · intro i
    exact (cell _ (mem_workspace.mpr (.inl (by omega)))).trans (h.keys i)

/-- The gather entry is justified directly by the physical return from
the selector. The high payload words remain readable on return. -/
theorem gather_selected (lay : Layout W B n d p) (pay : PayloadLayout W B src n p)
    (sel : Selection m B w X v) (data : Payload src Y v) (dest : v 217 = (B.dest : ℤ))
    (fit : Edge.FitsTable (W.env 0).width Y) :
    Runs W gather v (gatherTicks (chosen w X).length p)
      (gatherWrites B.dest (chosen w X).length p)
      (fun z => Selection m B w X z ∧ GatherInput src B.ids B.dest Y (chosen w X) z ∧
        Materialized z B.dest ((chosen w X).map Y)) := by
  have len := chosen_length w X
  have args : GatherInput src B.ids B.dest Y (chosen w X) v :=
    ⟨⟨data.base, data.stride, sel.output.args.dest, sel.output.count, dest⟩,
      data.table, sel.output.read⟩
  apply (gather_run (lay.gather pay len) args lay.sort.pack.count fit).result
  intro z fr post
  exact ⟨selection_keep lay len sel (fr.mono Finset.subset_union_right), post⟩

#print axioms preserved
#print axioms selection_keep
#print axioms gather_selected

end CVPRelease.DistinctRows
