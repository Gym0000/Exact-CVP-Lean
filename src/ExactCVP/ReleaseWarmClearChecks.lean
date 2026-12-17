import ExactCVP.ReleaseWarmClearCoin

/-! # Simultaneously empty endpoints and kernel dependency checks -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

namespace Boundary

/-- At size zero all five incoming bases may coincide. Registers 209 and
213 and both product cells start with the caller's own values. In particular
the empty product still has to be physically written twice. -/
theorem all_empty (old : Memory) (rest : Program) :
    let P := TapeRAM.image packedText 0 ++ rest
    ∃ s y, SameOutside (rg 200 8) old s ∧
      run P 149 (LinftySVP.Algorithm.init s) = PMF.pure y ∧
      y.pc = 297 ∧ y.halted = false ∧ y.mem 258 = 1 ∧ y.mem 259 = 1 ∧
      y.mem 213 = 260 ∧ y.mem 260 = old 260 ∧
      ∀ j, run P (149+j) (LinftySVP.Algorithm.init s) = run P j y := by
  intro P
  obtain ⟨s, regs, fr⟩ := install old 200 [258,0,258,258,258,258,old 206,0]
  let B : Basis 0 0 := 0
  let t : Fin 0 → ℚ := 0
  let w : Fin 0 → Bool := Fin.elim0
  have h : WarmTargets.Result (WarmTargets.packed 258 0 0) 0 B t w s :=
    ⟨⟨⟨regs 0, regs 1⟩, regs 2, regs 3, regs 4, regs 5, regs 7⟩,
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨y, ret, _, resume⟩ := packed_placed (x := LinftySVP.Algorithm.init s)
    (by decide : 257 < 258) h (fun i => Fin.elim0 i) rfl (At.self P).left
  have keep : y.mem 260 = s 260 := by
    apply ret.frame
    rw [packedWrites, Finset.mem_insert, footprint, mem_writes, mem_bank, limit_eq]
    decide
  exact ⟨s, y, fr, ret.deterministic, ret.next, ret.live,
    ret.result.left.scale.trans (by decide +kernel),
    ret.result.right.scale.trans (by decide +kernel), ret.result.next,
    keep.trans (fr 260 (by change 260 ∉ rg 200 8; rw [mem_rg]; decide)), resume⟩

end Boundary

/- These checks cover every executable entry, including the optional cache
images. The observations, frame sets and probability statements are specifications. -/
#print axioms move
#print axioms shift
#print axioms copy
#print axioms transpose
#print axioms header
#print axioms stage
#print axioms packGram
#print axioms side
#print axioms text
#print axioms code
#print axioms ticks
#print axioms width
#print axioms window
#print axioms limit
#print axioms tagged
#print axioms sampled
#print axioms packedText
#print axioms Caches.call
#print axioms Caches.both
#print axioms Caches.linked
#print axioms Caches.trialText
#print axioms Boundary.all_empty
#print axioms Boundary.no_rows
#print axioms Boundary.no_columns
#print axioms Boundary.relocated
#print axioms Boundary.coin_run

/- The main results are checked in their defining modules. Check the
auxiliary declarations here as well, including projections and bounds
which a downstream caller may use independently of the main results. -/
#print axioms mem_local
#print axioms start_exact
#print axioms advance_exact
#print axioms MoveSpace.high
#print axioms MoveArgs.keep
#print axioms Source.keep
#print axioms ctrl_moving
#print axioms Progress.control
#print axioms Progress.round
#print axioms mem_scan
#print axioms copy_setup
#print axioms shift_setup
#print axioms transpose_setup
#print axioms scan_exact
#print axioms linear_space
#print axioms offset_one
#print axioms copy_words
#print axioms mem_bank
#print axioms mem_writes
#print axioms scan_sub
#print axioms writes_sub
#print axioms keep_before
#print axioms keep_after
#print axioms keep_words
#print axioms keep_row
#print axioms keep_table
#print axioms scan_keep
#print axioms after_eq
#print axioms limit_eq
#print axioms scan_ticks
#print axioms text_size
#print axioms code_length
#print axioms size_exact
#print axioms desc_exact
#print axioms SideSpace.low
#print axioms SideSpace.raw
#print axioms SideSpace.layout
#print axioms raw_length
#print axioms vec_length
#print axioms raw_widths
#print axioms head_sub
#print axioms reserve_exact
#print axioms keep_packed
#print axioms Cleared.keep
#print axioms pair_fits
#print axioms gram_small
#print axioms denom_sub
#print axioms first_width
#print axioms widths
#print axioms keep_warm_reg
#print axioms keep_warm
#print axioms matrix_end
#print axioms Cleared.originals
#print axioms Cleared.product
#print axioms Cleared.rows
#print axioms Cleared.scoring
#print axioms Cleared.target
#print axioms Cleared.output_bits
#print axioms address_bound
#print axioms Placed.resume
#print axioms Placed.price
#print axioms tagged_clean
#print axioms tagged_size
#print axioms sampled_size
#print axioms save_exact
#print axioms saved_inputs
#print axioms extended
#print axioms warm_keeps
#print axioms save_room
#print axioms tagged_exact
#print axioms sampled_keeps
#print axioms Cleared.basis
#print axioms Result.tag
#print axioms packed_clean
#print axioms packed_size
#print axioms recover_exact
#print axioms after_recover
#print axioms fit_mono
#print axioms warm_mono
#print axioms inferred_fields
#print axioms restore_bound
#print axioms sampled_budget

#print axioms Caches.both_size
#print axioms Caches.both_clean
#print axioms Caches.mem_call
#print axioms Caches.count_eq
#print axioms Caches.mem_both
#print axioms Caches.mag_fits
#print axioms Caches.shape
#print axioms Caches.lengths_exact
#print axioms Caches.cache_layout
#print axioms Caches.exit_exact
#print axioms Caches.left_low
#print axioms Caches.right_low
#print axioms Caches.left_end
#print axioms Caches.right_end
#print axioms Caches.high_limit
#print axioms Caches.keep_old
#print axioms Caches.call_keep
#print axioms Caches.Saved.keep
#print axioms Caches.keep_cache
#print axioms Caches.held_sub
#print axioms Caches.first_sub
#print axioms Caches.second_sub
#print axioms Caches.next_sub
#print axioms Caches.exit_sub
#print axioms Caches.observe_keep
#print axioms Caches.linked_clean
#print axioms Caches.linked_size
#print axioms Caches.widen
#print axioms Caches.cleared_keep
#print axioms Caches.complete_of_return
#print axioms Caches.trial_size
#print axioms Caches.Complete.atTag

#print axioms Boundary.example_queries
#print axioms Boundary.example_fields
#print axioms Boundary.example_inputs
#print axioms Boundary.gram_words
#print axioms Boundary.install
#print axioms Boundary.fixture
#print axioms Boundary.line_rank
#print axioms Boundary.line_widths
#print axioms Boundary.line_queries
#print axioms Boundary.line_fixture

end CVPRelease.WarmClear
