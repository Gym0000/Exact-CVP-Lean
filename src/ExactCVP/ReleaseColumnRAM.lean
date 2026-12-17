import ExactCVP.ReleaseRefinement
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseGramScale
import ExactCVP.ReleaseColumnRAMBoundary
import ExactCVP.ReleaseColumnRAMMemory
import ExactCVP.ReleaseColumnRAMRelocated
import ExactCVP.ReleaseColumnRAMTransfers

/-!
# CVP release — physical denominator and column-cache phase

`phaseText` occupies 69 instructions and returns live. Its exact running
time in ticks is `34*m*n + 30*m + 31`. The first six instructions install
the arguments for the existing 30-instruction `DenomRAM.denomText`.
The last 33 instructions implement `transposeText`, which can also run
on an arbitrary signed integer table and trailing target.

The entry is the memory part of `Ports.Loaded` at any live PC, and the
full public client executes `SafeStart.fixed` from the tagged bit input.
The actual public PCs are 192, 198, 228 and 261. With `l = m*n+m`, p the
entry value of register 206 and `q = p+l`, the return bank is as follows.

* 30–37 and 200–209 retain their entry values, including the rank gate,
  schedule, shape, length, high field table and source pointers.
* 210–212 hold l, the high pair source and p.
* 213–217 hold m*n, p+m*n, q, q+n*m and q+l.
* 219 holds the original selected width and 220 the denominator product.
* `[p,q)` contains the scoring rows and target. `[q,q+l)` contains the
  Gram columns and target. The clean bank begins at q+l.
* 20–23 and the compiler control cell 256 are scratch.

`release` exposes the composable call at PC 192, `phase_placed` permits
arbitrary placement, and `cvp_release` starts at the original public bits.
`Cuts.arguments`, `Cuts.denominator` and `Cuts.scoring_at` identify the
actual intermediate executions. `Execution.bill` and `Placed.journal`
certify charges and temporary writes at every prefix. `transpose_release`
and `transpose_from_memory` need no caller-supplied word width.

`Placed.follows` and `stores_exact` give the complete ordered schedule
and one physical store per output word. `Placed.indirect` locates and
bounds every transferred signed word, including zero-valued stores.
For the original bit length L, `fee_poly` bounds the phase charge by
`5848*(L+1)^3` at PC 192, and `workingWidth L` is `4*L+23`.

`ports_client` locates the suffix inside the public linker.
`Placed.then_runs` and `prepend_refinement` compose with additional work.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (Program State WellFormed run execute bits space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (WordsAt PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

variable {m n : ℕ} {B : Basis m n} {t : Fin m → ℚ} {c : Schedule}
  {x : State} {P : Program}

/-- The release handoff. Both the exact library witness and the placed
execution return the very same memory. Even intermediate writes respect
the protected high fields, the public registers and the new clean bank. -/
theorem release (loaded : Ports.Loaded c B t x) (here : At P x.pc (code x.pc)) :
    let L := (cvpBits B t).length
    let p := (x.mem 206).toNat
    let l := m*n+m
    let q := p+l
    let k := ticks m n
    let E := writes p l
    ∃ z, Placed c B t P x z ∧
      Runs (window L m n) phaseText x.mem k E (fun u => u = z.mem ∧ Result c B t x.mem p q u) ∧
      PrefixIn phaseText x.mem k E ∧ run P k x = PMF.pure z ∧
      z.pc = 261 ∧ z.halted = false ∧ WellFormed z ∧
      SameOutside E x.mem z.mem ∧ Result c B t x.mem p q z.mem ∧
      DenomRAM.Prepared B t p z.mem ∧ Edge.TableAt z.mem q (GramScale.columns B t) ∧
      Edge.RowAt z.mem (q+n*m) (GramScale.rhs B t) ∧ Guest.Clean (q+l) z.mem ∧
      Chunks.Follows P x (phaseLog (x.mem 208).toNat p B t) ∧
      DenomRAM.Billed P x z k ∧ k ≤ 34*L+31 ∧ z.time ≤ x.time + fee L ∧
      z.peak ≤ max x.peak (space x.mem + extraSpace L) ∧
      (∀ i ≤ k, ∀ y ∈ (run P i x).support,
        SameOutside E x.mem y.mem ∧ Protected c B t x.mem y.mem ∧
        ∀ a, y.mem a = x.mem a ∨ bits (y.mem a) ≤ workingWidth L) ∧
      ∀ fuel, run P (k+fuel) x = run P fuel z := by
  rw [loaded.pc] at here
  obtain ⟨z, h, pc, live, well⟩ := loaded_placed loaded here
  have out := h.result
  exact ⟨z, h, h.runs, h.prefixIn, h.law, pc, live, well, (h.frame_at le_rfl h.exec.member).1,
    out, out.prepared, out.columns, out.rhs, out.clean, h.follows, h.exec.bill,
    ticks_le (Wire.cvpBits_entry_count B t), h.time_public loaded.pc,
    h.peak_at le_rfl h.exec.member, fun _ hi _ hy =>
      ⟨(h.frame_at hi hy).1, (h.frame_at hi hy).2, h.words_at hi hy⟩, h.resume⟩

/-- From the raw public image to a continuation at PC 261. The sole
schedule condition is used by SafeStart's positive-rank test. No basis
independence, position, product, width, or scratch hypothesis is needed. -/
theorem cvp_release (rest : Program) (B : Basis m n) (t : Fin m → ℚ)
    (schedule : 0 < n → 100000 ≤ c.q) :
    let H := fixed c ++ rest
    let xs := cvpBits B t
    let L := xs.length
    let d := SafeStart.fixedTicks c m n L
    let k := totalTicks c m n L
    let l := m*n+m
    let p := SafeStart.free L m n
    let q := p+l
    ∃ x z, Client c B t H x z ∧
      execute H xs d = PMF.pure x ∧ Ports.Loaded c B t x ∧
      run H (ticks m n) x = PMF.pure z ∧ execute H xs k = PMF.pure z ∧
      z.pc = 261 ∧ z.halted = false ∧ At H z.pc rest ∧
      Result c B t x.mem p q z.mem ∧
      WordsAt z.mem (z.mem 203).toNat (Input.fields B t) ∧
      DenomRAM.Prepared B t (z.mem 212).toNat z.mem ∧
      Edge.TableAt z.mem (z.mem 215).toNat (GramScale.columns B t) ∧
      Edge.RowAt z.mem (z.mem 216).toNat (GramScale.rhs B t) ∧
      z.mem 217 = ↑(q+l) ∧ Guest.Clean (z.mem 217).toNat z.mem ∧
      z.mem 219 = x.mem 210 ∧ z.mem 220 = ↑(Twice.inputDen B t) ∧
      (0 < m ∨ n = 0 → CVPBase.RAM.Relocate.Saved xs z.mem) ∧
      k ≤ 64*L+153 ∧ z.time ≤ budget c L ∧ WellFormed z ∧ z.peak ≤ budget c L ∧
      ∀ fuel, execute H xs (k+fuel) = run H fuel z := by
  obtain ⟨x, z, h, first, entry, law, pc, live, place, steps, time, well, peak, resume⟩ :=
    fixed_run rest B t schedule
  have out := h.result
  obtain ⟨rows, columns, target, clean, _⟩ := out.physical
  exact ⟨x, z, h, first, entry, h.phase.law, law, pc, live, place, out,
    out.protectedInput.fields.1, rows, columns, target, out.pointers.next, clean,
    out.savedWidth, out.prepared.common, h.saved, steps, time, well, peak, resume⟩

#print axioms descriptorOps
#print axioms pointerOps
#print axioms startOps
#print axioms matrixOps
#print axioms targetOps
#print axioms moveOps
#print axioms gather
#print axioms DenomRAM.denomText
#print axioms transposeText
#print axioms phaseText
#print axioms transposeCode
#print axioms code
#print axioms SafeStart.fixed
#print axioms fixed
#print axioms gatherTicks
#print axioms transposeTicks
#print axioms ticks
#print axioms totalTicks
#print axioms dataWidth
#print axioms workingWidth
#print axioms transposeFee
#print axioms feeAt
#print axioms fee
#print axioms extraSpace
#print axioms budget
#print axioms transpose_release
#print axioms transpose_from_memory
#print axioms phase_run
#print axioms loaded_run
#print axioms phase_placed
#print axioms phase_append
#print axioms Cuts.arguments
#print axioms Cuts.denominator
#print axioms Cuts.scoring_at
#print axioms Placed.journal
#print axioms Placed.accesses
#print axioms Placed.follows
#print axioms Placed.indirect
#print axioms Placed.stores
#print axioms stores_exact
#print axioms Placed.then_runs
#print axioms Result.physical
#print axioms Result.words
#print axioms Result.widths
#print axioms fee_poly
#print axioms feeAt_poly
#print axioms fee_rate
#print axioms budget_rate
#print axioms release
#print axioms Client.prefix_bounds
#print axioms fixed_run
#print axioms cvp_release
#print axioms ports_client
#print axioms prepend_refinement
#print axioms Boundary.empty
#print axioms Boundary.no_rows
#print axioms Boundary.long_fields
#print axioms Boundary.long_word
#print axioms Boundary.rectangular
#print axioms Boundary.relocated
#print axioms Boundary.huge_rank

end CVPRelease.ColumnRAM
