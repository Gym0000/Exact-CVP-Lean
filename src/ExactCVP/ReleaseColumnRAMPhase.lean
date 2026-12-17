import ExactCVP.ReleaseColumnRAMFrame

/-!
# One memory trace from the public bank

The two internal states are real boundaries. The first contains the newly
installed kernel arguments. The second contains the scoring table before
any column-cache write.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open SafeStart (free initialWidth)
variable {m n : ℕ} {v a b u : Memory} {B : Basis m n} {t : Fin m → ℚ} {c : Schedule}

structure Stages (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) (v a b u : Memory) : Prop where
  entry : Entry c B t v
  init : Trace (window (cvpBits B t).length m n) (block descriptorOps) v a 6 descriptorWrites
  setup : Setup c B t a
  kernel : Trace (window (cvpBits B t).length m n) DenomRAM.denomText a b
    (DenomRAM.ticks (m*n+m)) (DenomRAM.writes (free (cvpBits B t).length m n) (m*n+m))
  row : DenomRAM.Prepared B t (free (cvpBits B t).length m n) b
  copy : Trace (window (cvpBits B t).length m n) transposeText b u (transposeTicks m n)
    (transposeWrites (free (cvpBits B t).length m n + (m*n+m)) (m*n+m))
  cache : Cached (free (cvpBits B t).length m n) (free (cvpBits B t).length m n + (m*n+m))
    (rowData B t) (GramScale.rhs B t) u

/-- Retain the actual dimensions and base across both preparatory calls. -/
theorem source_of_kernel (entry : Entry c B t v) (init : SameOutside descriptorWrites v a)
    (kernel : SameOutside (DenomRAM.writes (free (cvpBits B t).length m n) (m*n+m)) a b)
    (row : DenomRAM.Prepared B t (free (cvpBits B t).length m n) b) :
    Source (free (cvpBits B t).length m n) (rowData B t) (GramScale.rhs B t) b := by
  let p := free (cvpBits B t).length m n
  have prior : SameOutside (writes p (m*n+m)) v b :=
    (init.mono Finset.subset_union_left).trans
      (kernel.mono (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))
  have ready := (entry.protected prior).input
  exact ⟨⟨ready.rank, ready.rows, ready.firstFree⟩, row.matrix t 0, row.left⟩

theorem stages (entry : Entry c B t v) : ∃ a b u, Stages c B t v a b u := by
  obtain ⟨a, init, setup⟩ := descriptor_trace entry
  obtain ⟨b, kernel, row⟩ := kernel_trace setup
  have source := source_of_kernel entry init.frame kernel.frame row
  obtain ⟨fit, width⟩ := prepared_fit row
  obtain ⟨u, copy, cache⟩ := transpose_trace (layout B t) source fit width
  exact ⟨a, b, u, entry, init, setup, kernel, row, copy, cache⟩

namespace Stages

variable (h : Stages c B t v a b u)
include h

theorem trace :
    let L := (cvpBits B t).length
    Trace (window L m n) phaseText v u (ticks m n) (writes (free L m n) (m*n+m)) := by
  intro L
  let E := writes (free L m n) (m*n+m)
  have head : descriptorWrites ⊆ E := Finset.subset_union_left
  have middle : DenomRAM.writes (free L m n) (m*n+m) ⊆ E :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have tail : transposeWrites (free L m n+(m*n+m)) (m*n+m) ⊆ E :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  exact (h.init.enlarge head).seq ((h.kernel.enlarge middle).seq (h.copy.enlarge tail))

theorem result :
    let p := free (cvpBits B t).length m n
    Result c B t v p (p+(m*n+m)) u := by
  intro p
  have hp : 257 < p := free_high ..
  have eq : p = (v 206).toNat := by rw [h.entry.ready.firstFree, Int.toNat_natCast]
  have fr := h.trace.frame
  have fixed := h.entry.protected fr
  have keep (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 212 ∨ i = 219) : u i = a i := by
    have hk : SameOutside (DenomRAM.writes p (m*n+m)) a b := h.kernel.frame
    have hc : SameOutside (transposeWrites (p+(m*n+m)) (m*n+m)) b u := h.copy.frame
    exact (hc i (by rw [mem_transpose]; omega)).trans (hk i (by rw [DenomRAM.mem_writes]; omega))
  have args := (h.setup.actual h.entry).1
  rw [← eq] at args
  have saved := (keep 219 (by decide) (by decide)).trans h.setup.saved
  exact ⟨eq, rfl, fixed,
    ⟨(keep 210 le_rfl (by decide)).trans args.count,
     (keep 211 (by decide) (by decide)).trans args.src,
     (keep 212 (by decide) (by decide)).trans args.dest⟩,
    saved.trans h.entry.pointers.width.symm, saved, prepared_keep h.row hp h.copy.frame,
    h.cache.pointers, h.cache.columns, h.cache.target, fixed.clean⟩

end Stages

/-- An exact composable execution from the memory interface, independent
of the program counter, host program and incoming clocks. -/
theorem phase_trace (entry : Entry c B t v) :
    let L := (cvpBits B t).length
    let p := (v 206).toNat
    let l := m*n+m
    ∃ u, Trace (window L m n) phaseText v u (ticks m n) (writes p l) ∧
      Result c B t v p (p+l) u := by
  obtain ⟨_, _, u, path⟩ := stages entry
  dsimp only
  rw [entry.ready.firstFree, Int.toNat_natCast]
  exact ⟨u, path.trace, path.result⟩

theorem phase_run (ready : SafeStart.Ready c B t v)
    (ptr : SafeStart.Pointers (cvpBits B t).length m n (initialWidth c n) v) :
    let p := (v 206).toNat
    let l := m*n+m
    Runs (window (cvpBits B t).length m n) phaseText v (ticks m n)
      (writes p l) (Result c B t v p (p+l)) := by
  obtain ⟨_, path, out⟩ := phase_trace (c := c) (B := B) (t := t) (v := v) ⟨ready,ptr⟩
  exact path.toExactRun.runs out

/-- The count and source address are obtained from the public bank.
The client supplies no cell locations, products or workspace conditions. -/
theorem loaded_run {x : State} (h : Ports.Loaded c B t x) :
    let p := (x.mem 206).toNat
    let l := m*n+m
    let q := p+l
    Runs (window (cvpBits B t).length m n) phaseText x.mem (ticks m n) (writes p l)
      (Result c B t x.mem p q) ∧ PrefixIn phaseText x.mem (ticks m n) (writes p l) := by
  obtain ⟨_, path, out⟩ := phase_trace (entry_of_loaded h)
  exact ⟨path.toExactRun.runs out, path.writes⟩

#print axioms stages
#print axioms Stages.result
#print axioms phase_trace
#print axioms phase_run
#print axioms loaded_run
end CVPRelease.ColumnRAM
