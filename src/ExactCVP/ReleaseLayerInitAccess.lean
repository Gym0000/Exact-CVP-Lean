import ExactCVP.ReleaseLayerInitRun

/-!
# Physical indirect accesses

Filtering jumps and direct arithmetic out of the log leaves one store of
each ID in descending order. No high cell is an operand, including on
the very first instruction of an iteration.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit
open Chunks (Access indirect)
open EmitPairs (Trace stores storeCells)

theorem store_order (a : Source) :
    (schedule a).filterMap id =
      (List.range a.u).reverse.map (fun i => Access.write (a.ids+i) i) := by
  suffices aux : ∀ j (hj : j ≤ a.u),
      (Edge.loopLog (idLog (u := a.u) a.ids) j hj).filterMap id =
        (List.range j).reverse.map (fun i => Access.write (a.ids+i) i) by
    rw [schedule,List.filterMap_append]
    exact aux a.u le_rfl
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Edge.loopLog,List.range_succ,List.reverse_append,List.map_append]
    simp only [List.filterMap_append,ih]
    rfl

theorem store_cells (a : Source) :
    stores (schedule a) = (List.range a.u).reverse.map (a.ids+·) := by
  rw [stores,store_order]
  generalize (List.range a.u).reverse = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    rfl

theorem store_coverage (a : Source) :
    (stores (schedule a)).toFinset = rg a.ids a.u := by
  ext q
  rw [store_cells,List.mem_toFinset,List.mem_map,mem_rg]
  simp only [List.mem_reverse,List.mem_range]
  constructor
  · rintro ⟨i,lt,rfl⟩
    omega
  · intro h
    exact ⟨q-a.ids,by omega,by omega⟩

theorem stores_once (a : Source) : (stores (schedule a)).Nodup := by
  apply (Multiset.toFinset_card_eq_card_iff_nodup
    (m := (stores (schedule a) : Multiset ℕ))).mp
  change (stores (schedule a)).toFinset.card = (stores (schedule a)).length
  rw [store_coverage,store_cells]
  simp [rg,Nat.card_Ico]

theorem writes_card {a : Source} (h : Valid a) : (writes a).card = 20+a.u := by
  have disj : Disjoint (headerRegs ∪ loopRegs) (rg a.ids a.u) := by
    have := h.ids
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_union,mem_header,mem_loop,mem_rg]
    omega
  rw [writes,fillWrites,← Finset.union_assoc,Finset.card_union_of_disjoint disj,
    show (headerRegs ∪ loopRegs).card = 20 by decide]
  simp [rg,Nat.card_Ico]

variable {W : Window} {a : Source} {P : Image} {s : CPU} {v : Mem} {b : Text}

/-- Covers all read cells of each fetched instruction, including direct
operands. Every high memory address is an ID destination. -/
def AccessBound (P : Image) (s : CPU) (a : Source) :=
  AtSteps P (ticks a.u) s (fun m op =>
    (∀ q ∈ Burst.readCells m op, q ≤ 256) ∧
    (∀ q ∈ memoryAddresses m op, 256 < q →
      q ∈ rg a.ids a.u ∧ writeTarget m op = some q) ∧
    (∀ x, indirect m (some op) = some x → ∃ i < a.u, Access.write (a.ids+i) i = x))

theorem access_bound (path : Trace W b s.mem v (ticks a.u) (writes a) (schedule a))
    (live : s.halted = false) (placed : At P s.pc (code b s.pc)) : AccessBound P s a := by
  intro j hj y hy on op fetch
  obtain ⟨_,instr,fetched,account⟩ := path.reads P s rfl live placed j hj y hy
  obtain rfl := Option.some.inj (fetched.symm.trans fetch)
  have lt : j < (schedule a).length := by rw [path.length]; exact hj
  have seen := path.observed P s rfl live placed j lt y hy
  rw [fetched] at seen
  have kind : ∀ x, indirect y.mem (some instr) = some x →
      ∃ i < a.u, Access.write (a.ids+i) i = x := by
    intro x eq
    have mem : x ∈ (schedule a).filterMap id :=
      List.mem_filterMap.mpr ⟨_,List.getElem_mem lt,seen.symm.trans eq⟩
    rw [store_order,List.mem_map] at mem
    simpa only [List.mem_reverse,List.mem_range] using mem
  have low : ∀ q ∈ Burst.readCells y.mem instr, q ≤ 256 := by
    intro q hq
    by_contra! high
    obtain ⟨_,_,bad⟩ := kind _ (account q hq high)
    contradiction
  refine ⟨low,?_,kind⟩
  intro q addr high
  rcases Burst.address_read_or_written _ _ _ addr with read | write
  · exact False.elim (high.not_ge (low q read))
  · have mem := path.writes P s rfl live placed j hj y hy on instr fetched q write
    rw [mem_writes] at mem
    exact ⟨mem_rg.mpr (by omega),write⟩

end CVPRelease.LayerInit
