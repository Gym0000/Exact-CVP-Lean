import ExactCVP.ReleasePrefix
import ExactCVP.ReleaseTicket
import ExactCVP.ReleaseWeights
import ExactCVP.ReleaseLookupChecks

/-!
# Charged cumulative lookup

`lookupText` takes the prefix descriptor in 200 through 202 and a natural ticket
in 203. It returns the least strict upper bound in 20, using the record count as
the sentinel. The two disjoint arrays can be adjacent in either order.

* `lookup_runs` and `lookup_placed` use the caller's window. `lookup_list` chooses
  the data width directly from the weight bound, record count and ticket.
* `Execution.phases` exposes the actual builder return and the following search.
  `Execution.reads` gives the entire ordered load trace, with distinct addresses.
* `Result.ticket`, `Result.pure_ticket`, `Result.miss` and `Result.ticketCell` refer
  to that same returned register. No positive-total hypothesis is required.
* `reuse_runs` and `reuse_placed` take another charged input in 203. They retain
  both arrays and the base and length in 200 and 201. `pair_placed` demonstrates
  two successive physical returns when 204 holds a second input at entry.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

variable {N b p q t : ℕ} {A : Fin N → ℕ} {w : Window} {m u : Memory}

/-- Charge the larger of the cumulative data width and the actual ticket
width. The layout, address limit and heap pointer are unchanged. -/
def pricedWindow (w : Window) (N b t : ℕ) : Window :=
  { w with width := max (b + addressBits N) (bits (t : ℤ)) }

theorem priced_valid (w : Window) (bounded : ∀ i, A i < 2^b) (ht : t < Weights.total A) :
    (pricedWindow w N b t).width = b + addressBits N :=
  max_eq_left (valid_ticket_bits bounded ht)

/-- Match register 20 against the physical table itself, including the
requirement that every earlier cumulative word is at most the ticket. -/
theorem Result.ticketCell (r : Result w p q b A t u) (i : Fin N) :
    u 20 = (i.val : ℤ) ↔ Prefix.TicketCell u q N t i.val := by
  constructor
  · intro hit
    refine ⟨i.isLt, ?_, (r.cut i).mp hit.le⟩
    intro j hj
    have key := r.cut ⟨j, hj.trans i.isLt⟩
    rw [hit] at key
    simp only at key
    omega
  · rintro ⟨_, low, high⟩
    have le := (r.cut i).mpr high
    rw [r.answer] at le ⊢
    apply Int.ofNat_inj.mpr
    have bound := Int.ofNat_le.mp le
    by_contra ne
    have lt := lt_of_le_of_ne bound ne
    let j : Fin N := ⟨Ticket.index (Weights.cumulative A) t, lt.trans i.isLt⟩
    exact (not_lt.mpr (low j.val lt)) ((r.cut j).mp r.answer.le)

/-- Direct list interface. Only the descriptor, input words and charged
ticket are specified. The output includes the reusable invariant, the
original encoding and every stored inclusive sum. -/
theorem lookup_list {ws : List ℕ} (shape : ws = List.ofFn A) (hne : 0 < N)
    (h : Prefix.Layout w p q N) (d : Prefix.Descriptor m p q N)
    (src : WordsAt m p (Prefix.encode ws)) (reg : m 203 = (t : ℤ))
    (bounded : ∀ a ∈ ws, a < 2^b) :
    Runs (pricedWindow w N b t) lookupText m (budget N) (writes q N) (fun u =>
      Result (pricedWindow w N b t) p q b A t u ∧
      WordsAt u p (Prefix.encode ws) ∧ WordsAt u q (Prefix.encode (Prefix.cumulative ws)) ∧
      (∀ i : Fin N, u (q+i.val) = (Weights.cumulative A i : ℤ)) ∧
      (∀ ht : t < Weights.total A, u 20 = ((Weights.ticket A ⟨t, ht⟩).val : ℤ)) ∧
      (∀ ht : t < Weights.Pure.total A, u 20 = ((Weights.Pure.ticket A ⟨t, ht⟩).val : ℤ)) ∧
      (u 20 = (N : ℤ) ↔ Weights.total A ≤ t)) := by
  subst ws
  have layout : Prefix.Layout (pricedWindow w N b t) p q N :=
    ⟨h.src, h.dst, h.separated, h.readEnd, h.writeEnd⟩
  have small (i : Fin N) : A i < 2^b := bounded _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  apply (lookup_runs hne layout d src reg small (le_max_left ..) (le_max_right ..)).result
  exact fun _ _ r => ⟨r, r.source, r.toResident.toTable.output, r.cells, r.ticket,
    r.pure_ticket, r.miss⟩

/-- A later ticket can be arbitrarily wide. Repricing the operands does not
change the physical table, the address bound or the number of instructions. -/
theorem Resident.reprice (r : Resident w p q b A m) (next : ℕ) :
    Resident (pricedWindow w N b next) p q b A m := by
  have h := r.layout
  exact ⟨⟨r.nonempty, ⟨h.src, h.dst, h.separated, h.readEnd, h.writeEnd⟩, r.bounded,
    le_max_left .., r.source, r.cells⟩, r.ptr, r.len⟩

theorem Result.again_any (r : Result w p q b A t u) (next : ℕ) :
    Runs (pricedWindow w N b next) reuseText (u.update 203 (next : ℤ))
      (2 + Ticket.budget N) reuseWrites (Result (pricedWindow w N b next) p q b A next) :=
  reuse_runs ((r.toResident.reprice next).withTicket next) (by simp) (le_max_right ..)

#print axioms Prefix.prefixText
#print axioms Ticket.search
#print axioms Weights.Pure.ticket
#print axioms shuffle
#print axioms refresh
#print axioms firstSearch
#print axioms lookupText
#print axioms reuseText
#print axioms Pass.body
#print axioms relay
#print axioms nextText
#print axioms pairText
#print axioms clean
#print axioms reuse_clean
#print axioms pair_clean
#print axioms text_sizes
#print axioms pair_size
#print axioms costs
#print axioms mem_searchWrites
#print axioms mem_reuseWrites
#print axioms mem_writes
#print axioms writes_eq
#print axioms reuse_subset
#print axioms mass_before
#print axioms mass_through
#print axioms sum_eq
#print axioms cell_eq
#print axioms sorted
#print axioms total_eq
#print axioms before_eq
#print axioms weight_eq
#print axioms index_iff
#print axioms index_ticket
#print axioms index_pure
#print axioms index_miss
#print axioms bounded_list
#print axioms total_bits
#print axioms cumulative_bits
#print axioms valid_ticket_bits
#print axioms table_of_prefix
#print axioms Table.input
#print axioms Table.output
#print axioms Table.last
#print axioms Table.data_bits
#print axioms Table.bounds
#print axioms Table.preserve
#print axioms Table.frame
#print axioms Resident.entry
#print axioms Resident.withTicket
#print axioms Result.searchResult
#print axioms Result.ticket
#print axioms Result.pure_ticket
#print axioms Result.miss
#print axioms Result.occurs
#print axioms Result.cut
#print axioms Result.ticketCell
#print axioms Result.skip_zero
#print axioms Result.plateau
#print axioms Result.all_zero
#print axioms Result.answer_bits
#print axioms widenPath
#print axioms shuffle_path
#print axioms refresh_path
#print axioms Built.total
#print axioms build_runs
#print axioms probes_length
#print axioms probes_nodup
#print axioms search_path
#print axioms first_path
#print axioms first_runs
#print axioms lookup_runs
#print axioms lookup_valid
#print axioms reuse_runs
#print axioms Result.again
#print axioms Pass.atom
#print axioms Pass.start
#print axioms Pass.advance
#print axioms Pass.fetch
#print axioms Pass.publish
#print axioms Pass.add_store
#print axioms Pass.reads_eq
#print axioms Pass.round
#print axioms Pass.loop
#print axioms Pass.path
#print axioms Pass.same_memory
#print axioms build_path
#print axioms lookup_path
#print axioms reuse_path
#print axioms ticks_le
#print axioms reuseTicks_le
#print axioms lookup_placed
#print axioms reuse_placed
#print axioms Placed.of_path
#print axioms Placed.returned
#print axioms Placed.trace
#print axioms Placed.prefixIn
#print axioms Placed.frame
#print axioms Placed.during
#print axioms Placed.charged
#print axioms Placed.toReturned
#print axioms input_outside
#print axioms distinct_loads
#print axioms inputs_mem
#print axioms Placed.probes_only
#print axioms Placed.no_input_load
#print axioms Placed.no_table_write
#print axioms Placed.resident_during
#print axioms Execution.reads
#print axioms Execution.loads
#print axioms Execution.read_only
#print axioms Execution.after_build
#print axioms Execution.no_reload
#print axioms next_path
#print axioms keep_next
#print axioms pair_runs
#print axioms pair_placed
#print axioms priced_valid
#print axioms lookup_list
#print axioms Resident.reprice
#print axioms Result.again_any
#print axioms Boundary.descriptor
#print axioms Boundary.zeros
#print axioms Boundary.wide_miss
#print axioms Boundary.cumulative
#print axioms Boundary.sample_input
#print axioms Boundary.counts
#print axioms Boundary.plateau
#print axioms Boundary.relocated
#print axioms Boundary.rejected

end CVPRelease.Lookup
