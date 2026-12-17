import ExactCVP.ReleaseSpineBudgetPrograms

/-!
# Proof dependencies

All executable definitions are checked separately in
`ReleaseSpineBudgetPrograms`. The checks here concern specifications,
transport, estimates and boundary proofs.
-/

namespace CVPRelease.SpineBudget

-- First-cut saving on the real edge order.
#print axioms filter_cut
#print axioms first_remaining
#print axioms initial
#print axioms outgoing
#print axioms edge_step
#print axioms edge_split
#print axioms edge_rank
#print axioms count
#print axioms total_append
#print axioms geometric
#print axioms records_le

-- Integer controllers and occurrence sums.
#print axioms batch_volume
#print axioms header_volume
#print axioms slots_le
#print axioms volume_pos
#print axioms emit_eq
#print axioms emit_le
#print axioms original_eq
#print axioms original_valid
#print axioms listVolume_eq
#print axioms recordLimit_le
#print axioms Emission
#print axioms emission
#print axioms Counts
#print axioms counts
#print axioms Counts.weighted

-- Joint support, typed rows and shared observations.
#print axioms table_words
#print axioms flatten_length
#print axioms TableSize
#print axioms Child
#print axioms tableSize_of_build
#print axioms suffix_mem
#print axioms head_width
#print axioms child
#print axioms parent_table
#print axioms shared
#print axioms kernel_rows
#print axioms history_totals
#print axioms HistoryBounds
#print axioms history
#print axioms prefix_iff
#print axioms prefix_step
#print axioms prefix_step_iff
#print axioms edge_at
#print axioms frame_at
#print axioms total_drop_le
#print axioms child_at
#print axioms live_at
#print axioms prefix_bounds
#print axioms next

-- Original list call.
#print axioms split_of_allowed
#print axioms raw_eq
#print axioms request_laws
#print axioms request_iff
#print axioms raw_iff
#print axioms raw_size
#print axioms measure_le
#print axioms pay
#print axioms Ledger
#print axioms ledger

-- Uniform estimates with dependent inputs.
#print axioms logarithm_le
#print axioms confidence_rate
#print axioms pad_rate
#print axioms pow_pad_rate
#print axioms residual_rate
#print axioms treeLimit_rate
#print axioms repetitions_rate
#print axioms saved_pow_rate
#print axioms Reduction
#print axioms direct_reduction
#print axioms hot_reduction
#print axioms Reduction.first_rate
#print axioms Reduction.cap_rate
#print axioms Reduction.rowLimit_rate
#print axioms Reduction.recordLimit_rate
#print axioms Reduction.listPower_rate
#print axioms Reduction.listVolume_rate
#print axioms Reduction.budget_rate
#print axioms envelope_rate
#print axioms direct_rate
#print axioms hot_rate
#print axioms charge_rate
#print axioms polynomial_rate

-- Reader, coefficient growth, and exact reservations.
#print axioms levelLimit_rate
#print axioms fieldLimit_rate
#print axioms increment_rate
#print axioms coefficients_rate
#print axioms markLimit_rate
#print axioms tapeUnit_rate
#print axioms index_le
#print axioms level_le
#print axioms Fields
#print axioms width_le
#print axioms sample_le
#print axioms prepare
#print axioms ReaderBound
#print axioms aux_reader
#print axioms Signed
#print axioms Signed.mono
#print axioms Signed.read
#print axioms signed_erase
#print axioms FrameFields
#print axioms frame_fields
#print axioms initial_fields
#print axioms auxBits_step
#print axioms recorded_tape
#print axioms mark_bound
#print axioms emit_bounds
#print axioms trace_bounds
#print axioms tape_bounds
#print axioms root_tape
#print axioms root_tape_header
#print axioms aux_tape_header
#print axioms root_tape_le
#print axioms root_bounds
#print axioms Arithmetic
#print axioms arithmetic

-- Actual program price, prefix invariants and public interfaces.
#print axioms Site.Fits
#print axioms Shape
#print axioms emit_shape
#print axioms original_shape
#print axioms scale_rate
#print axioms controller_rate
#print axioms meter_le
#print axioms counters
#print axioms loop_jumps
#print axioms price_le
#print axioms controllers
#print axioms edges_take
#print axioms prefix_total
#print axioms prefix_charge
#print axioms prefix_trace
#print axioms Cursor
#print axioms cursor
#print axioms cursor_step
#print axioms backwards_eq
#print axioms backwards_law
#print axioms Payment
#print axioms payment
#print axioms all_histories
#print axioms Payment.split
#print axioms Payment.given_iff
#print axioms output
#print axioms Original
#print axioms original_input
#print axioms Original.transport
#print axioms Sites.Fits
#print axioms perItem_rate
#print axioms Original.charge_le
#print axioms Priced
#print axioms priced
#print axioms before
#print axioms replay
#print axioms from_filter
#print axioms filtered
#print axioms replay_filtered
#print axioms cold_request
#print axioms hot_request
#print axioms scheduled_rates

-- Exact common tape, independent observer, stateful transfer.
#print axioms log_sum
#print axioms log_length
#print axioms blocks_step
#print axioms kernel_draw
#print axioms joint_capture_step
#print axioms joint_capture
#print axioms joint_replay
#print axioms request_capture
#print axioms request_replay
#print axioms bind_after_map
#print axioms erase_request
#print axioms Original.support_range
#print axioms Original.finite
#print axioms forestWidth_rate
#print axioms Original.width_le
#print axioms Payment.report
#print axioms Refines
#print axioms prefix_live
#print axioms reachable_cursor
#print axioms matches_of_refines
#print axioms prefix_transport
#print axioms stateful
#print axioms charge_eq
#print axioms Payment.weighted
#print axioms Measured
#print axioms measured_rate
#print axioms measured_direct
#print axioms measured_hot
#print axioms units
#print axioms controller_envelope

-- Boundary cases and the independent unreduced example.
#print axioms Boundary.threshold
#print axioms Boundary.full_cut
#print axioms Boundary.zero_rank
#print axioms Boundary.first_zero
#print axioms Boundary.empty_tables
#print axioms Boundary.fixture_plan
#print axioms Boundary.fixture_filter
#print axioms Boundary.fixture_counts
#print axioms Boundary.fixture_history
#print axioms Boundary.entry_eq
#print axioms Boundary.perpendicular
#print axioms Boundary.orthogonal
#print axioms Boundary.length_sq
#print axioms Boundary.independent
#print axioms Boundary.unreduced
#print axioms Boundary.window_lower
#print axioms Boundary.has_threshold
#print axioms Boundary.positive_split

end CVPRelease.SpineBudget
