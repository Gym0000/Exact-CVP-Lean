import ExactCVP.ReleaseCacheRAMSplit
import ExactCVP.ReleaseCacheRAMWire
import ExactCVP.ReleaseCacheRAMShear
import ExactCVP.ReleaseCacheRAMTests

/-! # Additional dependency checks for the component texts and helper proofs -/

namespace CVPRelease.CacheRAM

#print axioms initText
#print axioms pairText
#print axioms lineText
#print axioms rowText
#print axioms startOps
#print axioms pointersOps
#print axioms saveOps
#print axioms resetOps
#print axioms putOps
#print axioms closeOps
#print axioms bumpOps

#print axioms Buffers.layout
#print axioms Built.keep
#print axioms Charged.polynomial
#print axioms Charged.prefixIn
#print axioms Charged.runs
#print axioms Layout.count
#print axioms Layout.dim
#print axioms Layout.gram
#print axioms Layout.pair
#print axioms Layout.room
#print axioms Outer.control
#print axioms Outer.step
#print axioms Pointers.keep
#print axioms Resident.afterCache
#print axioms Resident.afterFull
#print axioms Resident.keep
#print axioms RowAtCache.keep
#print axioms Saved.afterGram
#print axioms Scan.control
#print axioms Scan.step
#print axioms Size.scale
#print axioms Sources.keep

#print axioms batch_clean
#print axioms batch_length
#print axioms batch_size
#print axioms clean
#print axioms close_accesses
#print axioms denominator_fits
#print axioms empty_dot
#print axioms empty_size
#print axioms end_eq
#print axioms field_bound
#print axioms forward_member
#print axioms full_clean
#print axioms full_length
#print axioms full_size
#print axioms full_source
#print axioms init_accesses
#print axioms limit_size
#print axioms lineLog_length
#print axioms line_sub
#print axioms linked_clean
#print axioms linked_length
#print axioms linked_size
#print axioms loop_member
#print axioms mem_bank
#print axioms mem_line
#print axioms mem_row
#print axioms packed_keep
#print axioms pairLog_length
#print axioms pointers_exact
#print axioms prepare_exact
#print axioms prepare_size
#print axioms program_length
#print axioms rate
#print axioms reset_exact
#print axioms rowLog_length
#print axioms row_accesses
#print axioms row_low
#print axioms row_member
#print axioms row_sub
#print axioms save_exact
#print axioms scale_congr
#print axioms square_length
#print axioms start_exact
#print axioms test_extra
#print axioms test_input
#print axioms test_layout
#print axioms text_size
#print axioms toBatch_size
#print axioms words_length

end CVPRelease.CacheRAM
