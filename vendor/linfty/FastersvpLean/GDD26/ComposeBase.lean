module

@[expose] public section


/-!
# GDD26: deterministic semantics and memory relocation for oracle substitution

## Modelling notes

This module uses the unchanged word-RAM model and the corrected `ComposeStatement`.
Its operational facts follow Appendix C.1.1; that appendix has no numbered lemmas
for deterministic iteration, relocation, or memory copying. Lemma C.2 concerns a
more general probabilistic bounded simulation, so it is not asserted verbatim here.
-/

/-!
## Deterministic semantics

### Modelling notes

The computational model and resource accounting are exactly those of `WordRAM.lean`.
For a deterministic program the PMF semantics is the pure distribution at the iterated
state transformer below. The transformer is total on all programs, with an arbitrary
zero-bit choice for `randBit`; its identification with the PMF semantics always assumes
`Program.Deterministic`. Appendix C.1.1 gives the computational model, rather than numbered
lemmas for these operational facts; the docstrings quote that appendix without inventing
paper lemma numbers.
-/

noncomputable section

namespace FasterSVP.GDD26.WordRAM.Compose

end FasterSVP.GDD26.WordRAM.Compose

/-!
## Interleaved-memory relocation

### Modelling notes

The memory and instruction semantics are those of `WordRAM.lean`, unchanged.  Logical
address `a` in lane `r` has physical address `3 * a + r`; lanes 0, 1 and 2 serve the
caller, subroutine and scratch space, respectively.  No address is reduced modulo the
word modulus: only stored values are words in this model.  These are operational
consequences of Appendix C.1.1, which has no numbered relocation lemma.  The quoted
paper statements below identify the model rather than attribute new numbered results
to the paper.  Oracle instructions are only relocated syntactically here; their
`stepO` effect requires the separate query/answer copying simulation.
-/

namespace FasterSVP.GDD26.WordRAM.Compose

end FasterSVP.GDD26.WordRAM.Compose

/-!
## Bit-string memory and cleanup

### Modelling notes

The functional memory operations, natural-valued cells, and normalization of nonzero words
to Boolean `true` are exactly those of `WordRAM.lean`. These lemmas describe the memory
effects required by copying and cleanup; they do not assert that these operations execute in
one machine instruction. Appendix C.1.1 gives the computational model without numbered
lemmas for these operational facts, so the docstrings quote that appendix without inventing
lemma numbers.
-/

namespace FasterSVP.GDD26.WordRAM.Compose

end FasterSVP.GDD26.WordRAM.Compose
