import ExactCVP.ReleaseLookupPlaced

/-!
# Read and write boundaries for the combined execution

The full log has distinct addresses. At the exact preprocessing boundary
the table becomes read-only, including during descriptor setup.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

variable {N b p q t k bound : ℕ} {A : Fin N → ℕ} {w : Window} {m u : Memory}
    {P : Program} {s z : State} {code : Text} {E : Finset ℕ}

theorem input_outside (h : Prefix.Layout w p q N) (i : Fin N) : p+i.val ∉ writes q N := by
  rw [mem_writes]
  have hp := h.src
  have sep := h.separated
  unfold apart at sep
  omega

theorem distinct_loads (h : Prefix.Layout w p q N) (A : Fin N → ℕ) (t : ℕ) :
    ((inputs p A ++ probes q A t).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append']
  refine ⟨?_, probes_nodup .., ?_⟩
  · rw [inputs, List.map_ofFn, List.nodup_ofFn]
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (show p+i.val = p+j.val from eq))
  · intro a ha hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    change q+j.val = p+i.val at eq
    have sep := h.separated
    unfold apart at sep
    omega

theorem inputs_mem (p : ℕ) (A : Fin N → ℕ) (a : ℕ) (v : ℤ) :
    (a,v) ∈ inputs p A ↔ ∃ i : Fin N, p+i.val = a ∧ (A i : ℤ) = v := by
  simp [inputs, List.mem_ofFn]

namespace Placed

variable (r : Placed w P s z code k bound E (Result w p q b A t) (probes q A t))
include r

/-- Every indirect load in the query is exactly a visited midpoint. -/
theorem probes_only (a : ℕ) (v : ℤ) :
    Ticket.Loaded P s k a v ↔ ∃ i ∈ Ticket.visits (Weights.cumulative A) t,
      q+i.val = a ∧ (Weights.cumulative A i : ℤ) = v := by
  rw [r.trace.loaded_iff, probes, Ticket.loadLog_mem]

theorem no_input_load (i : Fin N) (v : ℤ) : ¬ Ticket.Loaded P s k (p+i.val) v := by
  rw [r.probes_only]
  rintro ⟨j, _, eq, _⟩
  have sep := r.result.layout.separated
  unfold apart at sep
  omega

/-- The arrays survive every supported prefix of a query, even before its
first probe and before its return. -/
theorem resident_during (sub : E ⊆ searchWrites) {j : ℕ} (hj : j ≤ k) {v : State}
    (hv : v ∈ (run P j s).support) : Table w p q b A v.mem := by
  have fr : SameOutside searchWrites z.mem v.mem := by
    intro a ha
    have out : a ∉ E := fun hx => ha (sub hx)
    exact (r.during hj hv a out).trans (r.frame a out).symm
  exact r.result.toResident.toTable.frame fr

theorem no_table_write (sub : E ⊆ searchWrites) {j : ℕ} (hj : j < k) {v : State}
    (hv : v ∈ (run P j s).support) (live : v.halted = false) {op : Instr}
    (fetch : P[v.pc]? = some op) (i : Fin N) :
    writeTarget v.mem op ≠ some (q+i.val) := by
  intro eq
  have bad := sub (r.trace.writes j hj v hv live op fetch _ eq)
  rw [mem_searchWrites] at bad
  have := r.result.layout.dst
  omega

end Placed

namespace Execution

variable (r : Execution w P s z p q b A t)
include r

/-- Every input occurs exactly once in the ordered trace. The suffix consists
of distinct binary probes, and there are no further indirect reads. -/
theorem reads :
    Ticket.Executed P (writes q N) s (ticks A t) (inputs p A ++ probes q A t) ∧
    ((inputs p A ++ probes q A t).map Prod.fst).Nodup ∧
    (inputs p A ++ probes q A t).length ≤ N + (Nat.log 2 N + 1) := by
  refine ⟨r.toPlaced.trace, distinct_loads r.result.layout A t, ?_⟩
  rw [List.length_append, inputs, List.length_ofFn]
  exact Nat.add_le_add_left (probes_length ..) _

theorem loads (a : ℕ) (v : ℤ) :
    Ticket.Loaded P s (ticks A t) a v ↔
      (∃ i : Fin N, p+i.val = a ∧ (A i : ℤ) = v) ∨
      ∃ i ∈ Ticket.visits (Weights.cumulative A) t,
        q+i.val = a ∧ (Weights.cumulative A i : ℤ) = v := by
  rw [r.toPlaced.trace.loaded_iff, List.mem_append, inputs_mem, probes, Ticket.loadLog_mem]

/-- In particular the ticket input, the break cell and the rest of the caller's
pointer bank are never overwritten during preprocessing or search. -/
theorem read_only {j : ℕ} (hj : j ≤ ticks A t) {v : State} (hv : v ∈ (run P j s).support) :
    (∀ i : Fin N, v.mem (p+i.val) = s.mem (p+i.val)) ∧
    (∀ a, 203 ≤ a → a < 256 → v.mem a = s.mem a) ∧ v.mem 257 = s.mem 257 := by
  have f := r.toPlaced.during hj hv
  have hq := r.result.layout.dst
  exact ⟨fun i => f _ (input_outside r.result.layout i),
    fun a _ _ => f a (by rw [mem_writes]; omega), f 257 (by rw [mem_writes]; omega)⟩

/-- The suffix starts at the actual prefix return, with no memory substitution. -/
theorem after_build {j : ℕ} (hj : Prefix.prefixCost N ≤ j) (endOK : j ≤ ticks A t)
    {v : State} (hv : v ∈ (run P j s).support) : Table w p q b A v.mem := by
  obtain ⟨y, pre, query⟩ := r.phases
  rw [show j = Prefix.prefixCost N + (j - Prefix.prefixCost N) by omega,
    run_add, pre.returned, PMF.pure_bind] at hv
  unfold ticks at endOK
  exact query.resident_during (Finset.Subset.refl _) (by omega) hv

theorem no_reload :
    ∃ y, run P (Prefix.prefixCost N) s = PMF.pure y ∧
      ∀ (i : Fin N) (v : ℤ), ¬ Ticket.Loaded P y (3 + Ticket.ticks (Weights.cumulative A) t)
        (p+i.val) v := by
  obtain ⟨y, pre, query⟩ := r.phases
  exact ⟨y, pre.returned, query.no_input_load⟩

end Execution

end CVPRelease.Lookup
